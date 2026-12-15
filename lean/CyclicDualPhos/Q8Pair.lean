module

public import CyclicDualPhos.Q8Scale

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
def base (k : ℝ) (s : ℂ) := 1+(k:ℂ)*s+s^2/2
def off (k : ℝ) (s : ℂ) := s*((k:ℂ)+s/2)
def reserve (r : ℝ) := 3*r^2+r^4/4
def plus (v : Port) := v.1+v.2
def minus (v : Port) := v.1-v.2
def energy (v : Port) := ‖plus v‖^2 + ‖minus v‖^2

lemma reserve_pos {s : ℂ} (hs : s ≠ 0) : 0 < reserve ‖s‖ := by
  have h := norm_pos_iff.mpr hs
  unfold reserve
  positivity

lemma base_lower (k : ℝ) (s : ℂ) (hk : 2 ≤ k) (hs : 0 ≤ s.re) :
    1+reserve ‖s‖ ≤ ‖base k s‖^2 := by
  have e : ‖base k s‖^2 = 1 + reserve ‖s‖ + (k^2-4)*‖s‖^2 +
      2*k*s.re + 2*s.re^2 + k*s.re*‖s‖^2 := by
    unfold reserve base
    rw [show ‖s‖^4=(‖s‖^2)^2 by ring]
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,
      Complex.div_ofNat_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hk' : 0 ≤ k^2-4 := by nlinarith
  rw [e]
  have : 0 ≤ k := by linarith
  linarith [mul_nonneg hk' (sq_nonneg ‖s‖),mul_nonneg this hs, sq_nonneg s.re, mul_nonneg (mul_nonneg this hs) (sq_nonneg ‖s‖)]

lemma energy_id (v : Port) : energy v = 2*(‖v.1‖^2+‖v.2‖^2) := by
  simp only [energy,plus,minus,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
  ring

lemma epos {v : Port} (hv : v ≠ 0) : 0 < energy v := by
  rw [energy_id]
  by_cases h : v.1 = 0
  · have hh : v.2 ≠ 0 := fun he => hv (Prod.ext h he)
    have := norm_pos_iff.mpr hh
    positivity
  · have := norm_pos_iff.mpr h
    positivity

lemma terminal_energy {m : ℕ} {w : List Bool} {t : ℝ} {s : ℂ} {v : Port}
    (hs : 0 ≤ s.re) (e : back t s (layout m w) v = swap v) :
    energy (product t s w v) ≤ energy v := by
  have h : 1 ≤ ‖diagEntry s 1‖ := by
    have q := base_lower 4 s (by norm_num) hs
    have hr : 0 ≤ reserve ‖s‖ := by unfold reserve; positivity
    rw [show diagEntry s 1 = base 4 s by norm_num [base,diagEntry]]
    nlinarith [norm_nonneg (base 4 s)]
  have hpow := one_le_pow₀ h (n := m)
  rw [layout_eq] at e
  have he := congrArg energy e
  simp only [energy_id,swap,norm_mul,norm_pow] at he
  rw [energy_id,energy_id]
  have l := le_mul_of_one_le_left (norm_nonneg (product t s w v).1) hpow
  nlinarith [norm_nonneg (product t s w v).1]

def twice (t : ℝ) (s : ℂ) (v : Port) :=
  applyPair s t (applyPair s (-t) v)

set_option maxHeartbeats 600000 in
lemma pair_formula (t : ℝ) (s : ℂ) (v : Port) :
    plus (twice t s v) = (base 6 s)^2 * plus v -
      (t:ℂ)^2 * off 1 s * off 5 s * plus v - 4*t*s*off 1 s*minus v ∧
    minus (twice t s v) = (base 2 s)^2 * minus v -
      (t:ℂ)^2 * off 1 s * off 5 s * minus v + 4*t*s*off 5 s*plus v := by
  simp only [plus,minus,twice,applyPair,diagEntry,off,base]
  constructor <;> push_cast <;> ring

end CyclicDualPhos.Q8
