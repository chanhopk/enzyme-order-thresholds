module

public import CyclicDualPhos.Q8Chain

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
variable {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}

lemma abs_shift (x : ℂ) (h : 1 ≤ ‖x‖) (n : ℕ) :
    ‖(x^n)⁻¹-1‖ ≤ n*‖x-1‖ := by
  have z : x ≠ 0 := fun e => by rw [e,norm_zero] at h; norm_num at h
  have k : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_inv, show (x^n)⁻¹*x⁻¹-1=((x^n)⁻¹-1)*x⁻¹-(x-1)*x⁻¹ by
      field_simp; ring]
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul,Nat.cast_succ]
    nlinarith [mul_le_of_le_one_right (norm_nonneg ((x^n)⁻¹-1)) k,
      mul_le_of_le_one_right (norm_nonneg (x-1)) k]

lemma Run.tail (H : Run s t m w v) :
    ∃ d : ℂ, ‖d‖ ≤ 5*m*‖s‖ ∧ d.re ≤ 0 ∧
      product t s w v = ((1+d)*v.2,v.1) := by
  let x := diagEntry s 1
  have h : 1 ≤ ‖x‖ := by
    have q := base_lower 4 s (by norm_num) H.hs
    have hr : 0 ≤ reserve ‖s‖ := by unfold reserve; positivity
    rw [show x = base 4 s by norm_num [x,base,diagEntry]]
    nlinarith [norm_nonneg (base 4 s)]
  have a : ‖x-1‖ ≤ 5*‖s‖ := by
    rw [show x-1=4*s+s^2/2 by unfold x diagEntry; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_div,norm_pow, show ‖(4:ℂ)‖ = 4 by norm_num,
        show ‖(2:ℂ)‖ = 2 by norm_num]
    nlinarith [H.cut.1,H.small,norm_nonneg s]
  refine ⟨(x^m)⁻¹-1, (abs_shift x h m).trans ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) m)]
  · have q : ‖(x^m)⁻¹‖ ≤ 1 := by
      rw [norm_inv,norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h)
    rw [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm ((x^m)⁻¹)]
  · have e := H.close
    rw [layout_eq,Prod.ext_iff] at e
    have z : x ≠ 0 := fun f => by rw [f,norm_zero] at h; norm_num at h
    rw [add_sub_cancel]
    exact Prod.ext (by
      change _ = (x^m)⁻¹*v.2
      rw [← show x^m*(product t s w v).1 = v.2 from e.1,
          inv_mul_cancel_left₀ (pow_ne_zero _ z)]) e.2

lemma tail_weight (d : ℂ) (hd : d.re ≤ 0) (v : Port) :
    weight ((1+d)*v.2,v.1) ≤ weight v + 6*‖d‖*mix v + 3*‖d‖^2*energy v := by
  have e : weight ((1+d)*v.2,v.1) = weight v +
      d.re*(5*‖plus v‖^2+‖minus v‖^2)
      - 5*dotC (d*minus v) (plus v) - dotC (d*plus v) (minus v)
      + 6*‖d*v.2‖^2 := by
    simp only [weight,minus,plus,dotC,Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [e,norm_mul,mul_pow,energy_id]
  have a := (abs_le.mp (dot_bound (d*minus v) (plus v))).1
  have b := (abs_le.mp (dot_bound (d*plus v) (minus v))).1
  rw [norm_mul] at a b
  unfold mix
  linarith [mul_nonpos_of_nonpos_of_nonneg hd
      (show 0 ≤ 5*‖plus v‖^2+‖minus v‖^2 by positivity),
      mul_nonneg (sq_nonneg ‖d‖) (sq_nonneg ‖v.1‖)]

lemma Run.long_bound (H : Run s t m w v) (tiny : (m:ℝ)*t ≤ 1/1000000000) :
    (w.length:ℝ)*‖s‖ ≤ 150*m := by
  obtain ⟨d,hd,hr,he⟩ := H.tail
  have du : ‖d‖ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left H.cut.1 (Nat.cast_nonneg (α:=ℝ) m)]
  have g := grow H.hs H.ht H.small w v
  rw [he] at g
  have ev := epos H.hv
  apply le_of_mul_le_mul_right _ (mul_pos (norm_pos_iff.mpr H.ne) ev)
  linarith [tail_weight d hr v,mul_le_mul_of_nonneg_left (mix_le v) (norm_nonneg d),
    mul_le_mul_of_nonneg_right hd ev.le,
    mul_le_mul_of_nonneg_right (show ‖d‖^2 ≤ ‖d‖ by nlinarith [norm_nonneg d]) ev.le]
end CyclicDualPhos.Q8
