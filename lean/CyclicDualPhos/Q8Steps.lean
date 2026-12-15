module

public import CyclicDualPhos.Q8Gain

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

lemma e_nonneg (v : Port) : 0 ≤ energy v := by unfold energy; positivity
lemma e_le (v : Port) : energy v ≤ weight v := by
  unfold energy weight
  linarith [sq_nonneg ‖plus v‖]
lemma w_le (v : Port) : weight v ≤ 5*energy v := by
  unfold energy weight
  linarith [sq_nonneg ‖minus v‖]

lemma delta_abs {t : ℝ} (h : 0 ≤ t) (j : Bool) : |delta t j| = t := by
  cases j <;> simp [delta,abs_of_nonneg h]

lemma gains {s : ℂ} {t : ℝ} (hs : 0 ≤ s.re) (ht : 0 ≤ t)
    (small : t ≤ 1/1000) (v : Port) (j : Bool) :
    weight v + ‖s‖^2 * energy v ≤ weight (act s t j v) ∧
    energy v + (‖s‖^2 + 4*s.re)*energy v - 12*t*‖s‖*mix v ≤ energy (act s t j v) := by
  have a := row_gain (by norm_num : (2:ℝ) ≤ 6) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1) (by norm_num) hs (plus v) (minus v) (delta t j)
  have b := row_gain (by norm_num : (2:ℝ) ≤ 2) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 5) (by norm_num) hs (minus v) (plus v) (delta t j)
  rw [delta_abs ht, ← (channel s t j v).1] at a
  rw [delta_abs ht, ← (channel s t j v).2] at b
  have c : dotC (s*plus v) (minus v) + dotC (s*minus v) (plus v) =
      2*s.re*dotC (plus v) (minus v) := by
    simp [dotC,Complex.mul_re,Complex.mul_im]; ring
  have bound (x y : ℂ) : -(t*(‖x‖*‖y‖)) ≤ delta t j*dotC x y := by
    apply (abs_le.mp _).1
    rw [abs_mul,delta_abs ht]
    exact mul_le_mul_of_nonneg_left (dot_bound x y) ht
  have r : 3*‖s‖^2 ≤ reserve ‖s‖ := by
    unfold reserve; linarith [sq_nonneg (‖s‖^2)]
  have m := mix_le v
  have R := mul_le_mul_of_nonneg_right r (e_nonneg v)
  have re : 0 ≤ reserve ‖s‖ := by unfold reserve; positivity
  have q := mul_le_mul_of_nonneg_left m (mul_nonneg ht re)
  have z := mul_le_mul_of_nonneg_right small (mul_nonneg re (e_nonneg v))
  have i := mul_le_mul_of_nonneg_left (bound (plus v) (minus v)) hs
  have y := mul_le_mul_of_nonneg_left m (mul_nonneg ht hs)
  have jh := mul_le_mul_of_nonneg_right small (mul_nonneg hs (e_nonneg v))
  have ab := bound (s*plus v) (minus v)
  have ba := bound (s*minus v) (plus v)
  rw [norm_mul] at ab ba
  have C := congrArg (fun x : ℝ => 10*delta t j*x) c
  change 10*delta t j*(dotC (s*plus v) (minus v) + dotC (s*minus v) (plus v)) = 10*delta t j*(2*s.re*dotC (plus v) (minus v)) at C
  have za := mul_nonneg hs (e_nonneg v)
  have zb := mul_nonneg (sq_nonneg ‖s‖) (e_nonneg v)
  have zc := mul_nonneg ht (mul_nonneg re (e_nonneg v))
  constructor
  · unfold weight energy mix at *
    linarith only [a,b,C,R,q,z,i,y,jh,za,zb,zc,
      mul_nonneg re (sq_nonneg ‖plus v‖),mul_nonneg hs (sq_nonneg ‖plus v‖),
      mul_nonneg (sq_nonneg ‖s‖) (e_nonneg v), mul_nonneg ht (mul_nonneg re (e_nonneg v))]
  · unfold energy mix at *
    linarith only [a,b,R,q,z,ab,ba,zb,zc,mul_nonneg (sq_nonneg ‖s‖) (e_nonneg v),
      mul_nonneg ht (mul_nonneg re (e_nonneg v))]
end CyclicDualPhos.Q8
