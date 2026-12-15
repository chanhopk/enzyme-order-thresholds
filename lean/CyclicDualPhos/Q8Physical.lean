module

public import CyclicDualPhos.Q8Model

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

def substrate (s : ℂ) (u : ℝ) (v g : ℂ) := (u:ℂ)*((s+2)*v+4*g)/2
def free (t : ℝ) (s : ℂ) (b : Block) (v : Port) : Port :=
  match b with
  | none => (substrate s 1 v.1 v.1,0)
  | some j => (substrate s (1+delta t j) v.1 (total v),
               substrate s (1-delta t j) v.2 (total v))
def step (t : ℝ) (s : ℂ) (b : Block) (v : Port) : Port :=
  (v.1+s*((free t s b v).1+(used b v).1),v.2+s*((free t s b v).2+(used b v).2))
def back (t : ℝ) (s : ℂ) (bs : List Block) (v : Port) :=
  bs.foldr (step t s) v

lemma site_eq (s : ℂ) (u : ℝ) (g p x v : ℂ) :
    Site s u g p x v ↔ x = substrate s u v g ∧ p = v+s*(x+v) := by
  unfold Site substrate
  constructor
  · rintro ⟨h,k⟩
    constructor
    · linear_combination -h/2
    · linear_combination k
  · rintro ⟨h,k⟩
    constructor
    · linear_combination -2*h
    · linear_combination k

lemma cell_eq (t : ℝ) (s : ℂ) (b : Block) (p x v : Port) :
    Cell t s b p x v ↔ x = free t s b v ∧ p = step t s b v := by
  cases b <;> simp only [Cell, site_eq, Prod.ext_iff, free, total, step, used,
    Option.isSome, Bool.false_eq_true, ite_false, ite_true, add_zero, mul_zero] <;>
    constructor <;> intro h <;> obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h <;> simp_all

variable {t : ℝ} {s : ℂ} {bs : List Block} {p v : Port} {a : ℂ} {l : Prop}

lemma chain_info (h : Chain t s bs p v a l) :
    p = back t s bs v ∧ total p - total v = s*a ∧ (v = 0 → ¬ l) ∧
    ((∃ j, some j ∈ bs) → ¬ l → v = 0) := by
  induction bs generalizing p a l with
  | nil =>
    simp only [Chain] at h
    obtain ⟨rfl,rfl,k⟩ := h
    simp [back,k]
  | cons b bs ih =>
    rw [Chain] at h
    obtain ⟨x,w,d,L,hc,ht,rfl,hl⟩ := h
    rw [cell_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    obtain ⟨hw,hm,hz,hy⟩ := ih ht
    refine ⟨by rw [hw]; rfl, ?_, ?_, ?_⟩
    · unfold step total at *
      linear_combination hm
    · intro hv
      have hw0 : w = 0 := by
        rw [hw,hv]
        clear * - bs t s
        induction bs with
        | nil => rfl
        | cons b bs ih =>
          change step t s b (back t s bs 0) = 0
          rw [ih]
          cases b <;> simp [step,free,total,used,substrate]
      rw [hl]
      have hh := hz hv
      rw [hw0]
      cases b <;> simp [free,total,used,substrate,hh]
    · rintro ⟨j,hj⟩ hn
      rw [hl] at hn
      have nl : ¬ L := fun hL => hn (.inr (.inr hL))
      rcases List.mem_cons.mp hj with hb | hb
      · subst b
        have w0 : w = 0 := by
          by_contra ne
          exact hn (.inr (.inl ne))
        by_cases hs : ∃ i, some i ∈ bs
        · exact hy hs nl
        -- A suffix of private cells can pass a silent second coordinate only.
        -- With no active site its input and output coincide.
        have silent : ∀ (cs : List Block) (a : ℂ) (p : Port) (l : Prop),
            Chain t s cs p v a l → ¬ l → p = v := by
          intro cs
          induction cs with
          | nil => exact fun _ _ _ hh _ => (show _ ∧ _ from hh).1
          | cons c cs rec =>
            intro k u live H N
            rw [Chain] at H
            obtain ⟨x,z,y,q,e,f,_,g⟩ := H
            rw [g] at N
            simp only [not_or, not_not] at N
            rw [(cell_eq .. |>.mp e).2, step, ← (cell_eq .. |>.mp e).1,
              N.1,N.2.1]
            simpa using rec y z q f N.2.2
        exact (silent bs d w L ht nl).symm.trans w0
      · exact hy ⟨j,hb⟩ nl

lemma build (t : ℝ) (s : ℂ) (bs : List Block) (v : Port) :
    ∃ a l, Chain t s bs (back t s bs v) v a l := by
  induction bs with
  | nil => exact ⟨0,False,by simp [Chain,back]⟩
  | cons b bs ih =>
    obtain ⟨a,l,h⟩ := ih
    let w := back t s bs v
    let x := free t s b w
    exact ⟨total x + total (used b w) + a, x ≠ 0 ∨ used b w ≠ 0 ∨ l,
      by rw [Chain]; exact ⟨x,w,a,l,(cell_eq ..).mpr ⟨rfl,rfl⟩,h,rfl,Iff.rfl⟩⟩

lemma static (t : ℝ) (bs : List Block) (v : Port) : back t 0 bs v = v := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change step t 0 b (back t 0 bs v) = v
    simp [ih,step]

lemma static_mass (h : Chain t 0 bs p v a l) (eq : v.1 = v.2) :
    ∃ k : ℕ, bs.length ≤ k ∧ a = k * v.1 := by
  induction bs generalizing a l p with
  | nil =>
    obtain ⟨_,rfl,_⟩ := (show _ ∧ _ ∧ _ from h)
    exact ⟨0,by simp⟩
  | cons b bs ih =>
    rw [Chain] at h
    obtain ⟨x,w,d,L,hc,ht,rfl,_⟩ := h
    have hw := (chain_info ht).1.trans (static ..)
    subst w
    obtain ⟨k,hk,rfl⟩ := ih ht
    rw [(cell_eq ..).mp hc |>.1]
    cases b with
    | none =>
      refine ⟨k+4, by simp; omega, ?_⟩
      simp [free,substrate,used,total]
      ring
    | some j =>
      refine ⟨k+12, by simp; omega, ?_⟩
      simp [free,substrate,used,total,eq]
      ring

theorem mode_iff {m : ℕ} {w : List Bool} (nw : w ≠ []) :
    mode m w t s ↔ s ≠ 0 ∧ ∃ v : Port, v ≠ 0 ∧ back t s (layout m w) v = swap v := by
  have hit : ∃ j, some j ∈ layout m w := by
    cases w with
    | nil => contradiction
    | cons j l => exact ⟨j,by simp [layout]⟩
  constructor
  · rintro ⟨v,h⟩
    have hne : v ≠ 0 := fun hv => (chain_info h).2.2.1 hv trivial
    refine ⟨?_,v,hne,(chain_info h).1.symm⟩
    rintro rfl
    have hh := (chain_info h).1.trans (static ..)
    have he : v.1 = v.2 := congrArg Prod.snd hh
    obtain ⟨k,hk,ha⟩ := static_mass h he
    have pos : 0 < k := lt_of_lt_of_le (List.length_pos_of_mem hit.choose_spec) hk
    have hc : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    have hz := (mul_eq_zero.mp ha.symm).resolve_left hc
    exact hne (Prod.ext hz (he.symm.trans hz))
  · rintro ⟨hs,v,hv,hb⟩
    obtain ⟨a,l,h⟩ := build t s (layout m w) v
    rw [hb] at h
    have info := chain_info h
    have ha : a = 0 := (mul_eq_zero.mp (show s*a = 0 by
      rw [← info.2.1]; simp [total,swap,add_comm])).resolve_left hs
    have hl : l := by
      by_contra no
      exact hv (info.2.2.2 hit no)
    rw [ha, propext (iff_true_intro hl)] at h
    exact ⟨v,h⟩

end CyclicDualPhos.Q8
