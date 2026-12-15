module

public import CyclicDualPhos.Q8Steps

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

structure Run (s : ℂ) (t : ℝ) (m : ℕ) (w : List Bool) (v : Port) : Prop where
  hs : 0 ≤ s.re
  ne : s ≠ 0
  ht : 0 ≤ t
  small : t ≤ 1/1000
  hv : v ≠ 0
  nw : w ≠ []
  close : back t s (layout m w) v = swap v

variable {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}

lemma grow (hs : 0 ≤ s.re) (ht : 0 ≤ t) (sm : t ≤ 1/1000)
    (w : List Bool) (v : Port) :
    weight v + (w.length:ℝ)*‖s‖^2*energy v/5 ≤ weight (product t s w v) := by
  induction w with
  | nil => simp [product]
  | cons j l ih =>
    have g := (gains hs ht sm (product t s l v) j).1
    have z := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l.length)
      (sq_nonneg ‖s‖)) (e_nonneg v)
    have a : energy v ≤ 5*energy (product t s l v) := by
      linarith [w_le (product t s l v), e_le v]
    change _ ≤ weight (act s t j (product t s l v))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left a (sq_nonneg ‖s‖)]

lemma Run.window (H : Run s t m w v) {l : List Bool} (sub : l <:+ w) :
    energy v ≤ 5*energy (product t s l v) ∧ energy (product t s l v) ≤ 5*energy v := by
  have mono (b : List Bool) (u : Port) : weight u ≤ weight (product t s b u) := by
    have z := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b.length)
      (sq_nonneg ‖s‖)) (e_nonneg u)
    linarith [grow H.hs H.ht H.small b u]
  constructor
  · exact (e_le v).trans ((mono l v).trans (w_le _))
  · obtain ⟨q,hq⟩ := sub
    have a := mono q (product t s l v)
    rw [show product t s q (product t s l v) = product t s w v by
      rw [← hq]; simp [product,List.foldr_append]] at a
    linarith [e_le (product t s l v),w_le (product t s w v),terminal_energy H.hs H.close]

lemma Run.bad_step (H : Run s t m w v) :
    ∃ l : List Bool, l <:+ w ∧ ∃ j, energy (act s t j (product t s l v)) ≤
      energy (product t s l v) := by
  by_contra! h
  have f (q : List Bool) (sq : q <:+ w) :
      energy v ≤ energy (product t s q v) ∧
      (q ≠ [] → energy v < energy (product t s q v)) := by
    induction q with
    | nil => exact ⟨le_rfl,fun hn => (hn rfl).elim⟩
    | cons j l ih =>
      have sl := (List.suffix_cons j l).trans sq
      have k := (ih sl).1.trans_lt (h l sl j)
      exact ⟨k.le,fun _ => k⟩
  exact (not_lt.mpr (terminal_energy H.hs H.close)) ((f w (List.suffix_refl w)).2 H.nw)

lemma Run.cut (H : Run s t m w v) :
    ‖s‖ ≤ 6*t ∧ s.re ≤ 2*t*‖s‖ := by
  obtain ⟨l,sl,j,h⟩ := H.bad_step
  have e := (H.window sl).1
  have p : 0 < energy (product t s l v) := by linarith [epos H.hv]
  have r := norm_pos_iff.mpr H.ne
  have g := (gains H.hs H.ht H.small (product t s l v) j).2
  have k := mul_le_mul_of_nonneg_left (mix_le (product t s l v))
    (mul_nonneg H.ht r.le)
  have f : ‖s‖^2+4*s.re ≤ 6*t*‖s‖ := by
    apply le_of_mul_le_mul_right _ p
    linarith
  constructor
  · apply le_of_mul_le_mul_right _ r
    nlinarith [H.hs]
  · nlinarith [mul_nonneg H.ht r.le,sq_nonneg ‖s‖]

lemma Run.alignment (H : Run s t m w v) :
    ∃ l : List Bool, l <:+ w ∧ ‖s‖*energy v ≤ 60*t*mix (product t s l v) := by
  obtain ⟨l,sl,j,h⟩ := H.bad_step
  have g := (gains H.hs H.ht H.small (product t s l v) j).2
  refine ⟨l,sl,?_⟩
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr H.ne)
  linarith [mul_nonneg H.hs (e_nonneg (product t s l v)),
    mul_le_mul_of_nonneg_left (H.window sl).1 (sq_nonneg ‖s‖)]
end CyclicDualPhos.Q8
