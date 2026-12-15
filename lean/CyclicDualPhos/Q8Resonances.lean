module
public import CyclicDualPhos.Q8ThresholdData

/-! Sign of the displacement on every limiting harmonic and explicit growing witnesses. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge
open Complex Filter Topology

private lemma pos_eq (z : ℂ) : pos z = Complex.exp z ^ 6 := by
  unfold pos
  rw [show z * 6 = ((6 : ℕ) : ℂ) * z by push_cast; ring, Complex.exp_nat_mul]

private lemma neg_eq (z : ℂ) : neg z = Complex.exp z ^ 2 := by
  unfold neg
  rw [show z * 2 = ((2 : ℕ) : ℂ) * z by push_cast; ring, Complex.exp_nat_mul]

private lemma pos_eq_neg_cube (z : ℂ) : pos z = neg z ^ 3 := by
  rw [pos_eq, neg_eq, ← pow_mul]

private lemma odd_eq (z : ℂ) :
    odd z = Complex.exp z * (Complex.exp z ^ 3 - Complex.exp z) * (Complex.exp z - 1) ^ 2 / 2 := by
  let q := Complex.exp (z / 2)
  have hq2 : q ^ 2 = Complex.exp z := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq3 : q ^ 3 = part 0 z 2 := by
    dsimp [q]
    rw [part0, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq1 : q = part 0 z (-2) := by
    dsimp [q]
    rw [part0]
    congr 1; ring
  unfold odd oddPart halfA halfB
  rw [← hq3, ← hq1, ← hq2]
  ring

lemma simple {z : ℂ} (hz : critical z) : z.re = 0 ∧ dz z ≠ 0 := by
  have hspec : pos z = 1 ∨ neg z = -1 := by
    have h := mul_eq_zero.mp hz
    rcases h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hre : z.re = 0 := by
    rcases hspec with hp | hn
    · have h1 : ‖pos z‖ = 1 := by rw [hp, norm_one]
      rw [pos, Complex.norm_exp, mul_re, show (6 : ℂ).re = 6 by norm_num,
        show (6 : ℂ).im = 0 by norm_num, mul_zero, sub_zero, Real.exp_eq_one_iff] at h1
      linarith
    · have h1 : ‖neg z‖ = 1 := by rw [hn, norm_neg, norm_one]
      rw [neg, Complex.norm_exp, mul_re, show (2 : ℂ).re = 2 by norm_num,
        show (2 : ℂ).im = 0 by norm_num, mul_zero, sub_zero, Real.exp_eq_one_iff] at h1
      linarith
  refine ⟨hre, ?_⟩
  rcases hspec with hp | hn
  · have hn' : neg z ≠ -1 := by
      intro h
      have hp' := pos_eq_neg_cube z
      rw [hp, h] at hp'
      norm_num at hp'
    unfold dz
    rw [hp, sub_self, zero_mul, add_zero, mul_one]
    exact mul_ne_zero (by norm_num) (fun h => hn' (eq_neg_of_add_eq_zero_left h))
  · have hp' : pos z = -1 := by rw [pos_eq_neg_cube, hn]; norm_num
    unfold dz
    rw [hn, hp']
    norm_num

private lemma eq_im_mul_I {z : ℂ} (hz : z.re = 0) : z = (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [hz]

private lemma sq_of_re_zero {z : ℂ} (hz : z.re = 0) : z ^ 2 = -((z.im ^ 2 : ℝ) : ℂ) := by
  rw [eq_im_mul_I hz]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private lemma norm_exp_of_re_zero {z : ℂ} (hz : z.re = 0) : ‖Complex.exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma sq_norm_lt_four_of_sq_eq_neg_three {a : ℂ} (ha : a ^ 2 = -3) : ‖a‖ < 2 := by
  have h : ‖a‖ ^ 2 < 2 ^ 2 := by
    rw [← norm_pow, ha, show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  nlinarith [norm_nonneg a]

private lemma abs_odd_int_ge_one (k : ℤ) : (1 : ℝ) ≤ |2 * (k : ℝ) - 1| := by
  rcases le_or_gt k 0 with hk | hk
  · have h : 2 * (k : ℝ) - 1 ≤ -1 := by exact_mod_cast (by omega : 2 * k - 1 ≤ -1)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by exact_mod_cast (by omega : 1 ≤ 2 * k - 1)
    rw [abs_of_nonneg (by linarith)]
    exact h

private lemma abs_nz_int_ge_one {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [abs_of_nonneg (by linarith)]
    exact h'

private lemma shift_neg_branch {z : ℂ} (hz : neg z = -1) (hre : z.re = 0) (u : ℝ) :
    shift z u = (-3 * z.im ^ 2 + 2 * u * (z * Complex.exp z).re) / 4 := by
  have hp : pos z = -1 := by rw [pos_eq_neg_cube, hz]; norm_num
  have hw2 : Complex.exp z ^ 2 = -1 := by rw [← neg_eq, hz]
  have hdz : dz z = 4 := by unfold dz; rw [hp, hz]; norm_num
  have hdp : dp z = -3 * z ^ 2 := by unfold dp; rw [hp, hz]; ring
  have hodd : odd z = -2 * Complex.exp z := by
    rw [odd_eq, show Complex.exp z ^ 3 - Complex.exp z = -2 * Complex.exp z by
        linear_combination Complex.exp z * hw2,
      show (Complex.exp z - 1) ^ 2 = -2 * Complex.exp z by linear_combination hw2]
    linear_combination (2 * Complex.exp z) * hw2
  have hnum : -(dp z + (u : ℂ) * z * odd z) / dz z =
      (-3 * ((z.im ^ 2 : ℝ) : ℂ) + 2 * (u : ℂ) * (z * Complex.exp z)) / 4 := by
    rw [hdz, hdp, hodd, sq_of_re_zero hre]
    ring
  unfold shift
  rw [hnum]
  change ((-3 * ((z.im ^ 2 : ℝ) : ℂ) + 2 * (u : ℂ) * (z * Complex.exp z)) / ((4 : ℝ) : ℂ)).re = _
  rw [Complex.div_ofReal_re]
  simp [Complex.add_re, Complex.mul_re, sq]

private lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]; simp
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]; simp

private lemma below_neg {z : ℂ} (hz : neg z = -1) (hre : z.re = 0)
    {L : ℝ} (hL : 0 ≤ L) (b : Bool) (h : L < edge b) :
    shift z (direction b L) < 0 := by
  set y := z.im
  set w := Complex.exp z
  have hz_eq : z = (y : ℂ) * Complex.I := eq_im_mul_I hre
  have hexp : Complex.exp (2 * ((y : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    have h2 : Complex.exp (2 * ((y : ℂ) * Complex.I)) = neg z := by
      unfold neg
      rw [hz_eq]
      congr 1; ring
    rw [h2, hz]
    norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, show (2 : ℂ).re = 2 by norm_num,
    show (2 : ℂ).im = 0 by norm_num, mul_zero, mul_one, add_zero, zero_add, sub_zero,
    Complex.intCast_re, Complex.intCast_im] at him
  have hy : y = (2 * (k : ℝ) - 1) * Real.pi / 2 := by linarith
  have hpi := Real.pi_pos
  have habs_zw : |(z * w).re| ≤ |y| := by
    calc |(z * w).re| ≤ ‖z * w‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖w‖ := norm_mul _ _
      _ = |y| * 1 := by
        rw [eq_im_mul_I hre, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, norm_exp_of_re_zero hre]
      _ = |y| := mul_one _
  rw [shift_neg_branch hz hre]
  cases b
  · have he : edge false = 3 * Real.pi / 16 := rfl
    have hd : direction false L = -4 * L := by simp [direction, delta]
    rw [hd]
    have hy_ge : Real.pi / 2 ≤ |y| := by
      rw [hy, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hpi]
      have h1 := abs_odd_int_ge_one k
      nlinarith
    have hzw : -8 * L * (z * w).re ≤ 8 * L * |y| := by
      have := (abs_le.mp habs_zw).1
      nlinarith
    have hyp : 0 < |y| := by linarith
    have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hmain : -3 * |y| ^ 2 + 8 * L * |y| < 0 := by
      have : 8 * L - 3 * |y| < 0 := by linarith
      nlinarith [mul_neg_of_pos_of_neg hyp this]
    linarith
  · have he : edge true = 9 * Real.pi / 16 := rfl
    have hd : direction true L = 4 * L := by simp [direction, delta]
    rw [hd]
    by_cases hk0 : k = 0
    · subst hk0
      have hy0 : y = -Real.pi / 2 := by rw [hy]; norm_num
      have hw0 : w = -Complex.I := by
        dsimp [w]
        rw [hz_eq, hy0, show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I =
            -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
      have hzw0 : (z * w).re = -Real.pi / 2 := by
        rw [hz_eq, hy0, hw0]
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hzw0]
      nlinarith [sq_pos_of_ne_zero (by linarith : y ≠ 0)]
    · by_cases hk1 : k = 1
      · subst hk1
        have hy1 : y = Real.pi / 2 := by rw [hy]; norm_num
        have hw1 : w = Complex.I := by
          dsimp [w]
          rw [hz_eq, hy1, exp_pi_div_two_mul_I]
        have hzw1 : (z * w).re = -Real.pi / 2 := by
          rw [hz_eq, hy1, hw1]
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
          ring
        rw [hzw1]
        nlinarith [sq_pos_of_ne_zero (by linarith : y ≠ 0)]
      · have h3 : (3 : ℝ) ≤ |2 * (k : ℝ) - 1| := by
          rcases le_or_gt k (-1) with hm | hm
          · have h' : 2 * (k : ℝ) - 1 ≤ -3 := by exact_mod_cast (by omega : 2 * k - 1 ≤ -3)
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have h' : (3 : ℝ) ≤ 2 * (k : ℝ) - 1 := by exact_mod_cast (by omega : 3 ≤ 2 * k - 1)
            rw [abs_of_nonneg (by linarith)]
            exact h'
        have hy_ge : 3 * Real.pi / 2 ≤ |y| := by
          rw [hy, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hpi]
          nlinarith
        have hzw : 8 * L * (z * w).re ≤ 8 * L * |y| := by
          have := (abs_le.mp habs_zw).2
          nlinarith
        have hyp : 0 < |y| := by linarith
        have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        have hmain : -3 * |y| ^ 2 + 8 * L * |y| < 0 := by
          have : 8 * L - 3 * |y| < 0 := by linarith
          nlinarith [mul_neg_of_pos_of_neg hyp this]
        linarith

private lemma shift_pos_branch {z : ℂ} (hz : pos z = 1) (hre : z.re = 0) (u : ℝ) :
    shift z u = -(35 / 12) * z.im ^ 2 -
      ((u : ℂ) * z * (odd z / (1 + Complex.exp z ^ 2)) / 6).re := by
  set w := Complex.exp z
  have hn : 1 + w ^ 2 ≠ 0 := by
    intro h
    have hn' : neg z = -1 := by rw [neg_eq]; exact eq_neg_of_add_eq_zero_right h
    have hp' := pos_eq_neg_cube z
    rw [hz, hn'] at hp'
    norm_num at hp'
  have hdz : dz z = 6 * (1 + w ^ 2) := by
    unfold dz
    rw [hz, neg_eq]
    ring
  have hdp : dp z = -(35 / 2) * z ^ 2 * (1 + w ^ 2) := by
    unfold dp
    rw [hz, neg_eq]
    ring
  have hsplit : -(dp z + (u : ℂ) * z * odd z) / dz z =
      (35 / 12) * z ^ 2 - (u : ℂ) * z * (odd z / (1 + w ^ 2)) / 6 := by
    rw [hdz, hdp]
    field_simp
    ring
  unfold shift
  rw [hsplit, Complex.sub_re, sq_of_re_zero hre]
  have h1 : ((35 / 12 : ℂ) * -((z.im ^ 2 : ℝ) : ℂ)).re = -(35 / 12) * z.im ^ 2 := by
    rw [show (35 / 12 : ℂ) * -((z.im ^ 2 : ℝ) : ℂ) = (((-(35 / 12) * z.im ^ 2 : ℝ) : ℂ)) by
      push_cast; ring, Complex.ofReal_re]
  rw [h1]

private lemma below_pos {z : ℂ} (hz : pos z = 1) (hre : z.re = 0) (hne : z ≠ 0)
    {L : ℝ} (hL : 0 ≤ L) (b : Bool) (h : L < edge b) :
    shift z (direction b L) < 0 := by
  set y := z.im
  set w := Complex.exp z
  have hz_eq : z = (y : ℂ) * Complex.I := eq_im_mul_I hre
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hne
    rw [hz_eq, h0]
    simp
  have hpi := Real.pi_pos
  have hu_bnd : |direction b L| < 9 * Real.pi / 4 := by
    cases b
    · have he : edge false = 3 * Real.pi / 16 := rfl
      have hd : direction false L = -4 * L := by simp [direction, delta]
      rw [hd, abs_of_nonpos (by linarith)]
      linarith
    · have he : edge true = 9 * Real.pi / 16 := rfl
      have hd : direction true L = 4 * L := by simp [direction, delta]
      rw [hd, abs_of_nonneg (by linarith)]
      linarith
  have hw6 : w ^ 6 = 1 := by rw [← pos_eq, hz]
  have hfac : (w - 1) * (w + 1) * (w ^ 2 + w + 1) * (w ^ 2 - w + 1) = 0 := by
    linear_combination hw6
  rw [shift_pos_branch hz hre]
  have hre_bound (M : ℝ) (hM : ‖odd z / (1 + w ^ 2)‖ ≤ M) :
      -((direction b L : ℂ) * z * (odd z / (1 + w ^ 2)) / 6).re ≤
        |direction b L| * |y| * M / 6 := by
    have ha : -((direction b L : ℂ) * z * (odd z / (1 + w ^ 2)) / 6).re ≤
        ‖(direction b L : ℂ) * z * (odd z / (1 + w ^ 2)) / 6‖ :=
      neg_le.mp (abs_le.mp (Complex.abs_re_le_norm _)).1
    have hb : ‖(direction b L : ℂ) * z * (odd z / (1 + w ^ 2)) / 6‖ =
        |direction b L| * |y| * ‖odd z / (1 + w ^ 2)‖ / 6 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        eq_im_mul_I hre, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, show ‖(6 : ℂ)‖ = 6 by norm_num]
    rw [hb] at ha
    have hc : 0 ≤ |direction b L| * |y| / 6 := by positivity
    nlinarith
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hw1 : Complex.exp z = 1 := sub_eq_zero.mp h1
        have hodd0 : odd z = 0 := by rw [odd_eq, hw1]; norm_num
        rw [hodd0, zero_div, mul_zero, zero_div, Complex.zero_re, sub_zero]
        nlinarith [sq_pos_of_ne_zero hy_ne]
      · have hw1 : Complex.exp z = -1 := eq_neg_of_add_eq_zero_left h2
        have hodd0 : odd z = 0 := by rw [odd_eq, hw1]; norm_num
        rw [hodd0, zero_div, mul_zero, zero_div, Complex.zero_re, sub_zero]
        nlinarith [sq_pos_of_ne_zero hy_ne]
    · have hw1 : 1 + w ^ 2 ≠ 0 := by
        intro h0
        have hw2 : w ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
        have hw6' : w ^ 6 = -1 := by linear_combination (w ^ 4 - w ^ 2 + 1) * hw2
        rw [hw6] at hw6'; norm_num at hw6'
      have hw_ne : w ≠ 0 := Complex.exp_ne_zero z
      have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * h3
      have hw_sq1 : (w - 1) ^ 2 = -3 * w := by linear_combination h3
      have hw_1w2 : 1 + w ^ 2 = -w := by linear_combination h3
      have hw_sq2 : w ^ 2 = -w - 1 := by linear_combination h3
      have hodd_id : odd z / (1 + w ^ 2) = 3 * (2 * w + 1) / 2 := by
        have hw : Complex.exp z = w := rfl
        have hnum : odd z = 3 * (2 * w + 1) / 2 * (1 + w ^ 2) := by
          rw [odd_eq, hw, hw3, hw_sq1, hw_1w2]
          calc w * (1 - w) * (-3 * w) / 2
              = 3 * (w ^ 3 - w ^ 2) / 2 := by ring
            _ = 3 * (1 - (-w - 1)) / 2 := by rw [hw3, hw_sq2]
            _ = 3 * (2 * w ^ 2 + w) / (-2) := by rw [hw_sq2]; ring
            _ = 3 * (2 * w + 1) / 2 * (-w) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hw1]
      have hsq : (2 * w + 1) ^ 2 = -3 := by linear_combination 4 * h3
      have hnorm : ‖odd z / (1 + w ^ 2)‖ ≤ 3 := by
        rw [hodd_id, norm_div, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        have := sq_norm_lt_four_of_sq_eq_neg_three hsq
        linarith
      have hexp3 : Complex.exp (3 * ((y : ℂ) * Complex.I)) = 1 := by
        have h3' := hw3
        dsimp [w] at h3'
        rw [hz_eq, ← Complex.exp_nat_mul] at h3'
        simpa [show ((3 : ℕ) : ℂ) = 3 by norm_num] using h3'
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp3
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, show (3 : ℂ).re = 3 by norm_num,
        show (3 : ℂ).im = 0 by norm_num, show (2 : ℂ).re = 2 by norm_num,
        show (2 : ℂ).im = 0 by norm_num, mul_zero, mul_one, add_zero, zero_add, sub_zero,
        Complex.intCast_re, Complex.intCast_im] at him
      have hk_ne : k ≠ 0 := by
        intro h0
        rw [h0] at him
        simp only [Int.cast_zero, zero_mul] at him
        exact hy_ne (by linarith)
      have hy_ge : 2 * Real.pi / 3 ≤ |y| := by
        have hy' : y = (k : ℝ) * (2 * Real.pi) / 3 := by linarith
        rw [hy', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul,
          abs_of_pos (by linarith : 0 < 2 * Real.pi)]
        have h1 := abs_nz_int_ge_one hk_ne
        nlinarith
      have hb1 := hre_bound 3 hnorm
      have hyp : 0 < |y| := by linarith
      have hsqy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      have h1 : |direction b L| * |y| * 3 / 6 ≤ (9 * Real.pi / 8) * |y| := by
        nlinarith [hu_bnd]
      have h2 : (35 / 12) * y ^ 2 ≥ (35 * Real.pi / 18) * |y| := by
        rw [hsqy]
        nlinarith [mul_le_mul_of_nonneg_left hy_ge hyp.le]
      nlinarith
  · have hw1 : 1 + w ^ 2 ≠ 0 := by
      intro h0
      have hw2 : w ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
      have hw6' : w ^ 6 = -1 := by linear_combination (w ^ 4 - w ^ 2 + 1) * hw2
      rw [hw6] at hw6'; norm_num at hw6'
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero z
    have hw3 : w ^ 3 = -1 := by linear_combination (w + 1) * h4
    have hw_sq1 : (w - 1) ^ 2 = -w := by linear_combination h4
    have hw_1w2 : 1 + w ^ 2 = w := by linear_combination h4
    have hw_sq2 : w ^ 2 = w - 1 := by linear_combination h4
    have hodd_id : odd z / (1 + w ^ 2) = (2 * w - 1) / 2 := by
      have hw : Complex.exp z = w := rfl
      have hnum : odd z = (2 * w - 1) / 2 * (1 + w ^ 2) := by
        rw [odd_eq, hw, hw3, hw_sq1, hw_1w2]
        calc w * (-1 - w) * (-w) / 2
            = (w ^ 2 + w ^ 3) / 2 := by ring
          _ = ((w - 1) + (-1)) / 2 := by rw [hw_sq2, hw3]
          _ = (2 * (w - 1) - w) / 2 := by ring
          _ = (2 * w ^ 2 - w) / 2 := by rw [hw_sq2]
          _ = (2 * w - 1) / 2 * w := by ring
      rw [hnum, mul_div_cancel_right₀ _ hw1]
    have hsq : (2 * w - 1) ^ 2 = -3 := by linear_combination 4 * h4
    have hnorm : ‖odd z / (1 + w ^ 2)‖ ≤ 1 := by
      rw [hodd_id, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := sq_norm_lt_four_of_sq_eq_neg_three hsq
      linarith
    have hexp3 : Complex.exp (3 * ((y : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I) = 1 := by
      have h3' := hw3
      dsimp [w] at h3'
      rw [hz_eq, ← Complex.exp_nat_mul] at h3'
      rw [Complex.exp_add, Complex.exp_pi_mul_I,
        show (3 : ℂ) * ((y : ℂ) * Complex.I) = ((3 : ℕ) : ℂ) * ((y : ℂ) * Complex.I) by
          push_cast; ring, h3']
      norm_num
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp3
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, show (3 : ℂ).re = 3 by norm_num,
      show (3 : ℂ).im = 0 by norm_num, show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num, mul_zero, mul_one, add_zero, zero_add, sub_zero,
      Complex.intCast_re, Complex.intCast_im] at him
    have hy_ge : Real.pi / 3 ≤ |y| := by
      have hy' : y = (2 * (k : ℝ) - 1) * Real.pi / 3 := by linarith
      rw [hy', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_of_pos hpi]
      have h1 := abs_odd_int_ge_one k
      nlinarith
    have hb1 := hre_bound 1 hnorm
    have hyp : 0 < |y| := by linarith
    have hsqy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have h1 : |direction b L| * |y| * 1 / 6 ≤ (3 * Real.pi / 8) * |y| := by
      nlinarith [hu_bnd]
    have h2 : (35 / 12) * y ^ 2 ≥ (35 * Real.pi / 36) * |y| := by
      rw [hsqy]
      nlinarith [mul_le_mul_of_nonneg_left hy_ge hyp.le]
    nlinarith

lemma below {z : ℂ} (hz : critical z) (hn : z ≠ 0) {L : ℝ} (hL : 0 ≤ L) (b : Bool)
    (h : L < edge b) : shift z (direction b L) < 0 := by
  have hre := (simple hz).1
  rcases mul_eq_zero.mp hz with hp | hn'
  · exact below_pos (sub_eq_zero.mp hp) hre hn hL b h
  · exact below_neg (eq_neg_of_add_eq_zero_left hn') hre hL b h

lemma above {L : ℝ} (b : Bool) (h : edge b < L) :
    ∃ z : ℂ, critical z ∧ z ≠ 0 ∧ 0 < shift z (direction b L) := by
  have hpi := Real.pi_pos
  cases b
  · let z : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hre : z.re = 0 := by simp [z]
    have him : z.im = Real.pi / 2 := by simp [z]
    have hne : z ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      rw [him] at this
      simp at this
    have hneg : neg z = -1 := by
      unfold neg
      rw [show z * 2 = (Real.pi : ℂ) * Complex.I by dsimp [z]; push_cast; ring,
        Complex.exp_pi_mul_I]
    have hcrit : critical z := by unfold critical spec; rw [hneg]; norm_num
    have hw : Complex.exp z = Complex.I := by
      dsimp [z]
      exact exp_pi_div_two_mul_I
    have hzw : (z * Complex.exp z).re = -Real.pi / 2 := by
      rw [hw]
      dsimp [z]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    refine ⟨z, hcrit, hne, ?_⟩
    rw [shift_neg_branch hneg hre, him, hzw]
    have hd : direction false L = -4 * L := by simp [direction, delta]
    have he : edge false = 3 * Real.pi / 16 := rfl
    rw [hd]
    nlinarith [mul_pos hpi (show 0 < L - 3 * Real.pi / 16 by linarith)]
  · let z : ℂ := ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hre : z.re = 0 := by simp [z]
    have him : z.im = 3 * Real.pi / 2 := by simp [z]
    have hne : z ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      rw [him] at this
      simp at this
    have hneg : neg z = -1 := by
      unfold neg
      rw [show z * 2 = (Real.pi : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by
        dsimp [z]; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_two_pi_mul_I]
      norm_num
    have hcrit : critical z := by unfold critical spec; rw [hneg]; norm_num
    have hw : Complex.exp z = -Complex.I := by
      dsimp [z]
      rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I]
      ring
    have hzw : (z * Complex.exp z).re = 3 * Real.pi / 2 := by
      rw [hw]
      dsimp [z]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    refine ⟨z, hcrit, hne, ?_⟩
    rw [shift_neg_branch hneg hre, him, hzw]
    have hd : direction true L = 4 * L := by simp [direction, delta]
    have he : edge true = 9 * Real.pi / 16 := rfl
    rw [hd]
    nlinarith [mul_pos hpi (show 0 < L - 9 * Real.pi / 16 by linarith)]

end CyclicDualPhos.Q8.Edge
