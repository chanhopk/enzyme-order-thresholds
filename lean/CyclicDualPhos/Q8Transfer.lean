module

public import CyclicDualPhos.Q8Physical

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
def diagEntry (s : ℂ) (u : ℂ) := 1+(1+3*u)*s+u*s^2/2
def applyPair (s : ℂ) (d : ℂ) (v : Port) : Port :=
  (diagEntry s (1+d)*v.1+2*(1+d)*s*v.2,
    2*(1-d)*s*v.1+diagEntry s (1-d)*v.2)
def product (t : ℝ) (s : ℂ) (w : List Bool) (v : Port) :=
  w.foldr (fun j => applyPair s (delta t j)) v

lemma pair_eq (t : ℝ) (s : ℂ) (j : Bool) (v : Port) :
    step t s (some j) v = applyPair s (delta t j) v := by
  ext <;> simp [step,free,used,total,substrate,applyPair,diagEntry] <;> ring

lemma layout_eq (t : ℝ) (s : ℂ) (w : List Bool) (v : Port) (m : ℕ) :
    back t s (layout m w) v =
      ((diagEntry s 1)^m*(product t s w v).1,(product t s w v).2) := by
  have h : back t s (w.map some) v = product t s w v := by
    induction w with
    | nil => rfl
    | cons b bs ih =>
      change step t s (some b) (back t s (bs.map some) v) = _
      rw [ih,pair_eq]; rfl
  induction m with
  | zero => simp [layout,h]
  | succ m ih =>
    rw [show layout (m+1) w = none :: layout m w by simp [layout,List.replicate_succ]]
    change step t s none (back t s (layout m w) v) = _
    rw [ih]
    apply Prod.ext <;> simp [step,free,used,substrate,diagEntry,pow_succ] <;> ring

def detTest (Y : ℂ) (u v : Port) := Y*(u.1*v.2-v.1*u.2+v.1)+u.2-1

lemma columns (t : ℝ) (s : ℂ) (w : List Bool) (a b : ℂ) :
    product t s w (a,b) =
      (a*(product t s w (1,0)).1+b*(product t s w (0,1)).1,
       a*(product t s w (1,0)).2+b*(product t s w (0,1)).2) := by
  induction w with
  | nil => simp [product]
  | cons j w ih =>
    simp only [product,List.foldr_cons] at ih ⊢
    rw [ih]
    simp [applyPair]
    constructor <;> ring

lemma kernel_iff (A B C D : ℂ) :
    (∃ a b : ℂ, (a,b) ≠ (0:Port) ∧ A*a+B*b=0 ∧ C*a+D*b=0) ↔ A*D-B*C=0 := by
  constructor
  · rintro ⟨a,b,ne,h,k⟩
    by_cases ha : a=0
    · have hb : b≠0 := fun e => ne (Prod.ext ha e)
      apply (mul_eq_zero.mp (show (A*D-B*C)*b=0 by
        linear_combination A*k-C*h)).resolve_right hb
    · exact (mul_eq_zero.mp (show (A*D-B*C)*a=0 by
        linear_combination D*h-B*k)).resolve_right ha
  · intro h
    by_cases z : A=0 ∧ B=0
    · obtain ⟨rfl,rfl⟩ := z
      by_cases k : C=0 ∧ D=0
      · obtain ⟨rfl,rfl⟩ := k
        exact ⟨1,0,by simp⟩
      · refine ⟨-D,C,?_,by ring,by ring⟩
        intro e
        exact k ⟨congrArg Prod.snd e,neg_eq_zero.mp (congrArg Prod.fst e)⟩
    · refine ⟨-B,A,?_,by ring,by linear_combination h⟩
      intro e
      exact z ⟨congrArg Prod.snd e,neg_eq_zero.mp (congrArg Prod.fst e)⟩

theorem dispersion {m : ℕ} {w : List Bool} {t : ℝ} {s : ℂ} (nw : w ≠ []) :
    mode m w t s ↔ s ≠ 0 ∧
      detTest (diagEntry s 1 ^ m) (product t s w (1,0)) (product t s w (0,1)) = 0 := by
  rw [mode_iff nw]
  apply and_congr_right
  intro _
  let Y := diagEntry s 1 ^ m
  let u := product t s w (1,0)
  let v := product t s w (0,1)
  have eq : detTest Y u v = (Y*u.1)*v.2-(Y*v.1-1)*(u.2-1) := by
    unfold detTest; ring
  rw [eq,← kernel_iff]
  constructor
  · rintro ⟨⟨a,b⟩,hne,h⟩
    rw [layout_eq,columns,Prod.ext_iff] at h
    change Y*(a*u.1+b*v.1)=b ∧ a*u.2+b*v.2=a at h
    exact ⟨a,b,hne,by linear_combination h.1,by linear_combination h.2⟩
  · rintro ⟨a,b,hne,h,k⟩
    refine ⟨(a,b),hne,?_⟩
    rw [layout_eq,columns,Prod.ext_iff]
    change Y*(a*u.1+b*v.1)=b ∧ a*u.2+b*v.2=a
    exact ⟨by linear_combination h,by linear_combination k⟩
end CyclicDualPhos.Q8
