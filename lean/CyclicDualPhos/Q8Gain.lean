module

public import CyclicDualPhos.Q8Alternate

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open scoped ComplexConjugate

def weight (v : Port) := 5*‖plus v‖^2 + ‖minus v‖^2
def mix (v : Port) := ‖plus v‖*‖minus v‖
def act (s : ℂ) (t : ℝ) (j : Bool) := applyPair s (delta t j)
def dotC (x y : ℂ) := (x*conj y).re

lemma dot_bound (x y : ℂ) : |dotC x y| ≤ ‖x‖*‖y‖ := by
  simpa [dotC,norm_mul] using Complex.abs_re_le_norm (x*conj y)
lemma mix_le (v : Port) : 2*mix v ≤ energy v := by
  unfold mix energy
  nlinarith [sq_nonneg (‖plus v‖-‖minus v‖)]

lemma base_sq {k : ℝ} {s : ℂ} (hk : 2 ≤ k) (hs : 0 ≤ s.re) :
    1+reserve ‖s‖+4*s.re ≤ ‖base k s‖^2 := by
  have e : ‖base k s‖^2 = 1 + reserve ‖s‖ + (k^2-4)*‖s‖^2 +
      2*k*s.re + 2*s.re^2 + k*s.re*‖s‖^2 := by
    unfold reserve base
    rw [show ‖s‖^4=(‖s‖^2)^2 by ring]
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.one_re,
      Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hk' : 0 ≤ k^2-4 := by nlinarith
  rw [e]
  linarith [mul_nonneg hk' (sq_nonneg ‖s‖),mul_le_mul_of_nonneg_right hk hs,
    sq_nonneg s.re, mul_nonneg (mul_nonneg (by linarith : 0 ≤ k) hs) (sq_nonneg ‖s‖)]

lemma off_upper {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 6) (s : ℂ) :
    ‖off k s‖^2 ≤ 25*reserve ‖s‖ := by
  have h : ‖(k:ℂ)+s/2‖ ≤ 6+‖s‖/2 := by
    apply le_trans (norm_add_le ..)
    simp [abs_of_nonneg hk, hu]
  have g : ‖(k:ℂ)+s/2‖^2 ≤ 72+‖s‖^2/2 := by
    nlinarith [sq_nonneg (6-‖s‖/2),norm_nonneg ((k:ℂ)+s/2)]
  unfold off reserve
  rw [norm_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg ‖s‖),
    sq_nonneg ‖s‖,sq_nonneg (‖s‖^2)]

lemma row_gain {k l : ℝ} (hk : 2 ≤ k) (hu : k ≤ 6) (hl : 0 ≤ l) (hv : l ≤ 6)
    {s : ℂ} (hs : 0 ≤ s.re) (x y : ℂ) (d : ℝ) :
    (1+reserve ‖s‖+4*s.re)*‖x‖^2 + 2*d*l*dotC (s*y) x -
      52*|d| *reserve ‖s‖*(‖x‖*‖y‖) ≤ ‖base k s*x + d*off l s*y‖^2 := by
  have kk := off_upper (by linarith : 0 ≤ k) hu s
  have ll := off_upper hl hv s
  have cost : ‖off k s‖*‖off l s‖ + ‖s‖^2/2 ≤ 26*reserve ‖s‖ := by
    have hr : ‖s‖^2 ≤ reserve ‖s‖ := by
      unfold reserve; nlinarith [sq_nonneg ‖s‖,sq_nonneg (‖s‖^2)]
    nlinarith [sq_nonneg (‖off k s‖-‖off l s‖),sq_nonneg ‖s‖]
  have cross :
      dotC (off l s*y) (base k s*x) = l*dotC (s*y) x +
       (dotC (s^2*y) x / 2 + dotC (off l s*y) (off k s*x)) := by
    rw [show base k s = 1+off k s by unfold base off; ring]
    unfold dotC
    rw [show off l s = l*s + s^2/2 by unfold off; ring]
    simp [map_add,map_mul,Complex.mul_re,Complex.mul_im,pow_two]
    ring
  have err : |dotC (s^2*y) x / 2 + dotC (off l s*y) (off k s*x)| ≤
      26*reserve ‖s‖*(‖x‖*‖y‖) := by
    apply le_trans (abs_add_le ..)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have f := dot_bound (s^2*y) x
    have g := dot_bound (off l s*y) (off k s*x)
    simp only [norm_mul,norm_pow] at f g
    nlinarith only [f,g,mul_le_mul_of_nonneg_right cost
      (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  have ae := mul_le_mul_of_nonneg_left err (abs_nonneg d)
  rw [← abs_mul] at ae
  have ev := (abs_le.mp ae).1
  have form : ‖base k s*x + d*off l s*y‖^2 = ‖base k s*x‖^2 +
      ‖(d:ℂ)*off l s*y‖^2 + 2*d*dotC (off l s*y) (base k s*x) := by
    rw [add_comm (base k s*x),Complex.sq_norm,Complex.normSq_add,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    rw [mul_assoc (d:ℂ),mul_assoc (d:ℂ),Complex.re_ofReal_mul]
    unfold dotC
    ring
  rw [form,cross,norm_mul (base k s),mul_pow]
  linarith only [ev,sq_nonneg ‖(d:ℂ)*off l s*y‖,
    mul_le_mul_of_nonneg_right (base_sq hk hs) (sq_nonneg ‖x‖)]

lemma channel (s : ℂ) (t : ℝ) (j : Bool) (v : Port) :
    plus (act s t j v) = base 6 s*plus v + delta t j*off 1 s*minus v ∧
    minus (act s t j v) = base 2 s*minus v + delta t j*off 5 s*plus v := by
  simp only [act,plus,minus,applyPair,base,off,diagEntry]
  constructor <;> push_cast <;> ring
end CyclicDualPhos.Q8
