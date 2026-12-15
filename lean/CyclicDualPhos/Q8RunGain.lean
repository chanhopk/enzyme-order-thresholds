module

public import CyclicDualPhos.Q8ThresholdData

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge

private lemma dotC_add_left (x y z : ℂ) :
    dotC (x + y) z = dotC x z + dotC y z := by
  simp [dotC, add_mul]

private lemma dotC_add_right (x y z : ℂ) :
    dotC x (y + z) = dotC x y + dotC x z := by
  simp [dotC, mul_add]

private lemma dotC_ofReal_mul_left (r : ℝ) (x y : ℂ) :
    dotC ((r : ℂ) * x) y = r * dotC x y := by
  simp [dotC, mul_assoc]

private lemma dotC_ofReal_mul_right (r : ℝ) (x y : ℂ) :
    dotC x ((r : ℂ) * y) = r * dotC x y := by
  simp [dotC, Complex.mul_re, Complex.mul_im]
  ring

private lemma dotC_div_two_left (x y : ℂ) :
    dotC (x / 2) y = dotC x y / 2 := by
  simp [dotC, div_mul_eq_mul_div]

private lemma dotC_comm (x y : ℂ) : dotC x y = dotC y x := by
  simp [dotC, Complex.mul_re]
  ring

private lemma dotC_self_mul (s x : ℂ) : dotC (s * x) x = s.re * ‖x‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [dotC, Complex.mul_re, Complex.mul_im]
  ring

private lemma dotC_pair (s x y : ℂ) :
    dotC (s * x) y + dotC (s * y) x = 2 * s.re * dotC x y := by
  simp [dotC, Complex.mul_re, Complex.mul_im]
  ring

private lemma dotC_off_left (k : ℝ) (s x y : ℂ) :
    dotC (off k s * x) y = k * dotC (s * x) y + dotC (s^2 * x) y / 2 := by
  rw [show off k s * x = (k : ℂ) * (s * x) + (s^2 * x) / 2 by unfold off; ring]
  rw [dotC_add_left, dotC_ofReal_mul_left, dotC_div_two_left]

private lemma off_prod {a b : ℝ} (ha0 : 0 ≤ a) (ha6 : a ≤ 6) (hb0 : 0 ≤ b) (hb6 : b ≤ 6)
    (s : ℂ) : ‖off a s‖ * ‖off b s‖ ≤ 25 * reserve ‖s‖ := by
  have ha := off_upper ha0 ha6 s
  have hb := off_upper hb0 hb6 s
  nlinarith [sq_nonneg (‖off a s‖ - ‖off b s‖)]

private lemma dotC_off_bound {a b : ℝ} (ha0 : 0 ≤ a) (ha6 : a ≤ 6) (hb0 : 0 ≤ b) (hb6 : b ≤ 6)
    (s x y : ℂ) : |dotC (off a s * x) (off b s * y)| ≤ 25 * reserve ‖s‖ * (‖x‖ * ‖y‖) := by
  calc |dotC (off a s * x) (off b s * y)|
      ≤ ‖off a s * x‖ * ‖off b s * y‖ := dot_bound _ _
    _ = (‖off a s‖ * ‖off b s‖) * (‖x‖ * ‖y‖) := by simp only [norm_mul]; ring
    _ ≤ (25 * reserve ‖s‖) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_right (off_prod ha0 ha6 hb0 hb6 s) (by positivity)

private lemma dotC_add_add (x dx y dy : ℂ) :
    dotC (x + dx) (y + dy) - dotC x y = dotC dx y + dotC x dy + dotC dx dy := by
  rw [dotC_add_left, dotC_add_right, dotC_add_right]
  ring

private lemma cross_diff (s : ℂ) (d : ℝ) (p q : ℂ) :
    dotC (base 6 s * p + (d : ℂ) * off 1 s * q) (base 2 s * q + (d : ℂ) * off 5 s * p) -
      dotC p q =
      6 * dotC (s * p) q + 2 * dotC (s * q) p + d * s.re * (‖q‖^2 + 5 * ‖p‖^2) +
      (dotC (s^2 * p) q / 2 + dotC (s^2 * q) p / 2 +
       d * (dotC (s^2 * q) q / 2) + d * (dotC (s^2 * p) p / 2) +
       dotC (off 6 s * p) (off 2 s * q) +
       d * dotC (off 6 s * p) (off 5 s * p) +
       d * dotC (off 1 s * q) (off 2 s * q) +
       d^2 * dotC (off 1 s * q) (off 5 s * p)) := by
  let dp := off 6 s * p + (d : ℂ) * (off 1 s * q)
  let dq := off 2 s * q + (d : ℂ) * (off 5 s * p)
  have hp : base 6 s * p + (d : ℂ) * off 1 s * q = p + dp := by
    simp only [dp, base, off]; ring
  have hq : base 2 s * q + (d : ℂ) * off 5 s * p = q + dq := by
    simp only [dq, base, off]; ring
  rw [hp, hq, dotC_add_add]
  have h1 : dotC dp q = 6 * dotC (s * p) q + dotC (s^2 * p) q / 2 +
      d * (s.re * ‖q‖^2 + dotC (s^2 * q) q / 2) := by
    simp only [dp, dotC_add_left, dotC_ofReal_mul_left, dotC_off_left]
    rw [dotC_self_mul]
    ring
  have h2 : dotC p dq = 2 * dotC (s * q) p + dotC (s^2 * q) p / 2 +
      d * (5 * s.re * ‖p‖^2 + dotC (s^2 * p) p / 2) := by
    rw [dotC_comm p dq]
    simp only [dq, dotC_add_left, dotC_ofReal_mul_left, dotC_off_left]
    rw [dotC_self_mul]
    ring
  have h3 : dotC dp dq =
      dotC (off 6 s * p) (off 2 s * q) +
      d * dotC (off 6 s * p) (off 5 s * p) +
      d * dotC (off 1 s * q) (off 2 s * q) +
      d^2 * dotC (off 1 s * q) (off 5 s * p) := by
    simp only [dp, dq, dotC_add_left, dotC_add_right,
      dotC_ofReal_mul_left, dotC_ofReal_mul_right]
    ring
  rw [h1, h2, h3]
  ring

private lemma dotC_sq_bound (s x y : ℂ) :
    |dotC (s^2 * x) y| ≤ reserve ‖s‖ * (‖x‖ * ‖y‖) := by
  have hsR : ‖s‖^2 ≤ reserve ‖s‖ := by
    unfold reserve; nlinarith [sq_nonneg ‖s‖, sq_nonneg (‖s‖^2)]
  calc |dotC (s^2 * x) y|
      ≤ ‖s^2 * x‖ * ‖y‖ := dot_bound _ _
    _ = ‖s‖^2 * (‖x‖ * ‖y‖) := by simp only [norm_mul, norm_pow]; ring
    _ ≤ reserve ‖s‖ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right hsR (by positivity)

private lemma cross_err_bound {s : ℂ} {d t : ℝ} (hd : |d| = t) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : ℂ) :
    |dotC (s^2 * p) q / 2 + dotC (s^2 * q) p / 2 +
     d * (dotC (s^2 * q) q / 2) + d * (dotC (s^2 * p) p / 2) +
     dotC (off 6 s * p) (off 2 s * q) +
     d * dotC (off 6 s * p) (off 5 s * p) +
     d * dotC (off 1 s * q) (off 2 s * q) +
     d^2 * dotC (off 1 s * q) (off 5 s * p)| ≤ 51 * reserve ‖s‖ * (‖p‖^2 + ‖q‖^2) := by
  set R := reserve ‖s‖
  have hR0 : 0 ≤ R := by unfold R reserve; positivity
  have ht2 : t^2 ≤ 1 := by nlinarith
  have he1 : |dotC (s^2 * p) q / 2| ≤ R * (‖p‖ * ‖q‖) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (dotC_sq_bound s p q) (by norm_num)
  have he2 : |dotC (s^2 * q) p / 2| ≤ R * (‖p‖ * ‖q‖) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_comm ‖p‖ ‖q‖]
    exact div_le_div_of_nonneg_right (dotC_sq_bound s q p) (by norm_num)
  have he3 : |d * (dotC (s^2 * q) q / 2)| ≤ R * ‖q‖^2 / 2 := by
    rw [abs_mul, hd, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hq2 := dotC_sq_bound s q q
    rw [← sq] at hq2
    calc t * (|dotC (s^2 * q) q| / 2)
        ≤ 1 * (R * ‖q‖^2 / 2) :=
          mul_le_mul ht1 (div_le_div_of_nonneg_right hq2 (by norm_num)) (by positivity) (by norm_num)
      _ = R * ‖q‖^2 / 2 := one_mul _
  have he4 : |d * (dotC (s^2 * p) p / 2)| ≤ R * ‖p‖^2 / 2 := by
    rw [abs_mul, hd, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hp2 := dotC_sq_bound s p p
    rw [← sq] at hp2
    calc t * (|dotC (s^2 * p) p| / 2)
        ≤ 1 * (R * ‖p‖^2 / 2) :=
          mul_le_mul ht1 (div_le_div_of_nonneg_right hp2 (by norm_num)) (by positivity) (by norm_num)
      _ = R * ‖p‖^2 / 2 := one_mul _
  have he5 : |dotC (off 6 s * p) (off 2 s * q)| ≤ 25 * R * (‖p‖ * ‖q‖) :=
    dotC_off_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) s p q
  have he6 : |d * dotC (off 6 s * p) (off 5 s * p)| ≤ 25 * R * ‖p‖^2 := by
    rw [abs_mul, hd]
    have h65 := dotC_off_bound (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 5) (by norm_num) s p p
    rw [← sq] at h65
    calc t * |dotC (off 6 s * p) (off 5 s * p)|
        ≤ 1 * (25 * R * ‖p‖^2) := mul_le_mul ht1 h65 (abs_nonneg _) (by norm_num)
      _ = 25 * R * ‖p‖^2 := one_mul _
  have he7 : |d * dotC (off 1 s * q) (off 2 s * q)| ≤ 25 * R * ‖q‖^2 := by
    rw [abs_mul, hd]
    have h12 := dotC_off_bound (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 2) (by norm_num) s q q
    rw [← sq] at h12
    calc t * |dotC (off 1 s * q) (off 2 s * q)|
        ≤ 1 * (25 * R * ‖q‖^2) := mul_le_mul ht1 h12 (abs_nonneg _) (by norm_num)
      _ = 25 * R * ‖q‖^2 := one_mul _
  have he8 : |d^2 * dotC (off 1 s * q) (off 5 s * p)| ≤ 25 * R * (‖p‖ * ‖q‖) := by
    rw [abs_mul, abs_pow, hd]
    have h15 := dotC_off_bound (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 5) (by norm_num) s q p
    rw [mul_comm ‖q‖ ‖p‖] at h15
    calc t^2 * |dotC (off 1 s * q) (off 5 s * p)|
        ≤ 1 * (25 * R * (‖p‖ * ‖q‖)) := mul_le_mul ht2 h15 (abs_nonneg _) (by norm_num)
      _ = 25 * R * (‖p‖ * ‖q‖) := one_mul _
  have htri : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℝ,
      |a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8| ≤
        |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| := by
    intro a1 a2 a3 a4 a5 a6 a7 a8
    have := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8
    have := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7
    have := abs_add_le (a1 + a2 + a3 + a4 + a5) a6
    have := abs_add_le (a1 + a2 + a3 + a4) a5
    have := abs_add_le (a1 + a2 + a3) a4
    have := abs_add_le (a1 + a2) a3
    have := abs_add_le a1 a2
    linarith
  have hmix : 2 * (‖p‖ * ‖q‖) ≤ ‖p‖^2 + ‖q‖^2 := by
    nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  have hRmix : 2 * (R * (‖p‖ * ‖q‖)) ≤ R * (‖p‖^2 + ‖q‖^2) := by
    have := mul_le_mul_of_nonneg_left hmix hR0
    linarith only [this]
  have hREdef : R * (‖p‖^2 + ‖q‖^2) = R * ‖p‖^2 + R * ‖q‖^2 := by ring
  refine le_trans (htri _ _ _ _ _ _ _ _) ?_
  linarith only [he1, he2, he3, he4, he5, he6, he7, he8, hRmix, hREdef]

lemma run_gain {s : ℂ} {t : ℝ} (hs : 0 ≤ s.re) (ht : 0 ≤ t) (small : t ≤ 1/1000)
    (v : Port) (j : Bool) :
    energy v - 2 * delta t j * dotC (plus v) (minus v) + (s.re + ‖s‖^2)*energy v ≤
    energy (act s t j v) - 2 * delta t j * dotC (plus (act s t j v)) (minus (act s t j v)) := by
  set p := plus v
  set q := minus v
  set d := delta t j
  set R := reserve ‖s‖
  set E := energy v
  have hd : |d| = t := delta_abs ht j
  have hd2 : d^2 = t^2 := by
    rw [← sq_abs, hd]
  have hR0 : 0 ≤ R := by unfold R reserve; positivity
  have hsR : 3 * ‖s‖^2 ≤ R := by unfold R reserve; linarith [sq_nonneg (‖s‖^2)]
  have hE0 : 0 ≤ E := e_nonneg v
  have hRE : 0 ≤ R * E := mul_nonneg hR0 hE0
  have hmix : 2 * (‖p‖ * ‖q‖) ≤ E := mix_le v
  have ha := row_gain (by norm_num : (2:ℝ) ≤ 6) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num) hs p q d
  have hb := row_gain (by norm_num : (2:ℝ) ≤ 2) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 5) (by norm_num) hs q p d
  rw [hd, ← (channel s t j v).1] at ha
  rw [hd, ← (channel s t j v).2] at hb
  have hcross := cross_diff s d p q
  rw [← (channel s t j v).1, ← (channel s t j v).2] at hcross
  set err :=
    dotC (s^2 * p) q / 2 + dotC (s^2 * q) p / 2 +
    d * (dotC (s^2 * q) q / 2) + d * (dotC (s^2 * p) p / 2) +
    dotC (off 6 s * p) (off 2 s * q) +
    d * dotC (off 6 s * p) (off 5 s * p) +
    d * dotC (off 1 s * q) (off 2 s * q) +
    d^2 * dotC (off 1 s * q) (off 5 s * p)
  have herr_abs : |err| ≤ 51 * R * E :=
    cross_err_bound hd ht (by linarith only [small]) p q
  have hderr : 2 * d * err ≤ 102 * t * R * E := by
    have h2 : |2 * d * err| ≤ 2 * t * (51 * R * E) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), hd]
      exact mul_le_mul_of_nonneg_left herr_abs (by positivity)
    linarith only [(abs_le.mp h2).2]
  have hpair : dotC (s * p) q + dotC (s * q) p = 2 * s.re * dotC p q := dotC_pair s p q
  have hlin : 2 * d * dotC (s * q) p + 10 * d * dotC (s * p) q -
      2 * d * (6 * dotC (s * p) q + 2 * dotC (s * q) p) =
      -(4 * d * s.re * dotC p q) := by
    have hmul := congrArg (fun x : ℝ => -2 * d * x) hpair
    linarith only [hmul]
  have hre1 : 4 * d * s.re * dotC p q ≤ s.re * E := by
    have h1 : |4 * d * s.re * dotC p q| ≤ 4 * t * s.re * (‖p‖ * ‖q‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), hd,
        abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (dot_bound p q) (by positivity)
    have h2 : 4 * t * s.re * (‖p‖ * ‖q‖) ≤ 2 * t * s.re * E := by
      have := mul_le_mul_of_nonneg_left hmix (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) hs)
      linarith only [this]
    have h3 : 2 * t * (s.re * E) ≤ 1 * (s.re * E) :=
      mul_le_mul_of_nonneg_right (by linarith only [small]) (mul_nonneg hs hE0)
    linarith only [(abs_le.mp h1).2, h2, h3]
  have hre2 : 2 * d^2 * s.re * (‖q‖^2 + 5 * ‖p‖^2) ≤ s.re * E := by
    rw [hd2]
    have hEdef : E = ‖p‖^2 + ‖q‖^2 := rfl
    have h5 : ‖q‖^2 + 5 * ‖p‖^2 ≤ 5 * E := by
      rw [hEdef]; linarith only [sq_nonneg ‖q‖]
    have h1 : 2 * t^2 * s.re * (‖q‖^2 + 5 * ‖p‖^2) ≤ 10 * t^2 * (s.re * E) := by
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg t)) hs)
      linarith only [this]
    have h2 : 10 * t^2 ≤ 1 := by nlinarith only [ht, small]
    have h3 : 10 * t^2 * (s.re * E) ≤ 1 * (s.re * E) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hs hE0)
    linarith only [h1, h3]
  have hrow_mix : 104 * t * R * (‖p‖ * ‖q‖) ≤ 52 * t * R * E := by
    have := mul_le_mul_of_nonneg_left hmix (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 52) ht) hR0)
    linarith only [this]
  have hRbudget : 154 * t * R * E ≤ (2/3) * (R * E) := by
    have h1 := mul_le_mul_of_nonneg_right (show 154 * t ≤ 2/3 by linarith only [small]) hRE
    linarith only [h1]
  have hRnorm : ‖s‖^2 * E ≤ (1/3) * (R * E) := by
    have := mul_le_mul_of_nonneg_right hsR hE0
    linarith only [this]
  have hEdef : E = ‖p‖^2 + ‖q‖^2 := rfl
  have hEact : energy (act s t j v) = ‖plus (act s t j v)‖^2 + ‖minus (act s t j v)‖^2 := rfl
  have hsum : (1 + R + 4 * s.re) * E + 2 * d * dotC (s * q) p + 10 * d * dotC (s * p) q -
      104 * t * R * (‖p‖ * ‖q‖) ≤ energy (act s t j v) := by
    have hE1 : (1 + R + 4 * s.re) * E =
        (1 + R + 4 * s.re) * ‖p‖^2 + (1 + R + 4 * s.re) * ‖q‖^2 := by
      rw [hEdef]; ring
    have hqp : ‖q‖ * ‖p‖ = ‖p‖ * ‖q‖ := mul_comm _ _
    rw [hqp] at hb
    change (1 + R + 4 * s.re) * ‖p‖^2 + 2 * d * 1 * dotC (s * q) p -
      52 * t * R * (‖p‖ * ‖q‖) ≤ ‖plus (act s t j v)‖^2 at ha
    change (1 + R + 4 * s.re) * ‖q‖^2 + 2 * d * 5 * dotC (s * p) q -
      52 * t * R * (‖p‖ * ‖q‖) ≤ ‖minus (act s t j v)‖^2 at hb
    linarith only [ha, hb, hE1, hEact]
  have hcross2 :
      2 * d * dotC (plus (act s t j v)) (minus (act s t j v)) - 2 * d * dotC p q =
      2 * d * (6 * dotC (s * p) q + 2 * dotC (s * q) p) +
      2 * d^2 * s.re * (‖q‖^2 + 5 * ‖p‖^2) + 2 * d * err := by
    have hmul := congrArg (fun x : ℝ => 2 * d * x) hcross
    linarith only [hmul]
  have hmain_lhs : (1 + R + 4 * s.re) * E = E + R * E + 4 * (s.re * E) := by ring
  have hgoal_rhs : (s.re + ‖s‖^2) * E = s.re * E + ‖s‖^2 * E := by ring
  linarith only [hsum, hcross2, hlin, hderr, hre1, hre2, hrow_mix, hRbudget, hRnorm,
    hmain_lhs, hgoal_rhs, mul_nonneg hs hE0]

end CyclicDualPhos.Q8.Edge
