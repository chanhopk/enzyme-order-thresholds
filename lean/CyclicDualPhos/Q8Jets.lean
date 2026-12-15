module
public import CyclicDualPhos.Q8Reflection

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex Filter Topology

def z0 := ((Real.pi:ℂ)/3)*Complex.I
def root6 := ((Real.sqrt 3:ℂ)+Complex.I)/2
def E := root6^2

lemma E_ne : E ≠ 0 := by
  have h : root6.im = 1/2 := by simp [root6]
  have k : root6 ≠ 0 := fun e => by rw [e] at h; norm_num at h
  exact pow_ne_zero _ k

lemma exp_sixth : Complex.exp (z0/2) = root6 := by
  rw [show z0/2 = ((Real.pi/6:ℝ):ℂ)*Complex.I by unfold z0; push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_six]; simp [root6]
  · rw [Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_six]; simp [root6]

lemma sqThree : (Real.sqrt 3:ℂ)^2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

lemma unity : root6^4+1 = E := by
  unfold E root6
  apply Complex.ext <;>
    simp [pow_succ,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),
      congrArg (fun a : ℝ => a^2) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))]

lemma exp_one : Complex.exp (z0*6) = 1 := by
  rw [show z0*6 = Real.pi*Complex.I+Real.pi*Complex.I by unfold z0; ring,
    Complex.exp_add,Complex.exp_pi_mul_I]; norm_num

lemma part0 (z g : ℂ) : part 0 z g = Complex.exp (z*(4+g)/4) := by
  simp [part,slopeLog,center]

lemma part_low : part 0 z0 (-2) = root6 := by
  rw [part0,show z0*(4+ -2)/4=z0/2 by ring,exp_sixth]
lemma part_high : part 0 z0 2 = root6^3 := by
  rw [part0,show z0*(4+2)/4=(↑(3:ℕ):ℂ)*(z0/2) by push_cast; ring,
    Complex.exp_nat_mul,exp_sixth]

lemma odd_at : oddPart (halfA 0 z0 2) (halfB 0 z0 2) =
    Complex.I*(Real.sqrt 3:ℂ)/2 * E := by
  unfold halfA halfB oddPart
  rw [part_low,part_high]
  have j : root6^4 = root6^2-1 := by have q := unity; unfold E at q; linear_combination q
  have k : Complex.I*(Real.sqrt 3:ℂ) = 2*root6^2-1 := by
    unfold root6
    linear_combination -sqThree/2 - Complex.I_sq/2
  rw [k]
  unfold E
  linear_combination (norm := ring) (root6^8/2-root6^6/2-root6^4+root6^2/2) * j

def mainExp (p z : ℂ) := Complex.exp (slopeLog p (z*(center (p*z)+2)))
def corr (p z : ℂ) := 32*ret p z*oddPart (halfA p z 2) (halfB p z 2)
set_option maxHeartbeats 1000000 in
lemma on_line (p z : ℂ) : chart p 0 0 z =
    (mainExp p z-1)*(part p z (-2)^4+1) + p*corr p z := by
  have hp : mainExp p z = part p z 2 ^ 4 := by
    rw [part, ← Complex.exp_nat_mul,mainExp]
    congr 1; push_cast; ring
  rw [hp]
  simp only [chart,gap_zero,zero_mul,Complex.exp_zero,ex_zero,corr,evenPart,
    halfA,halfB,discr]
  ring

@[simp] lemma center_root : mainExp 0 z0 = 1 := by
  norm_num [mainExp,slopeLog,center,exp_one]
@[simp] lemma chart_root : chart 0 0 0 z0 = 0 := by rw [on_line]; simp
end CyclicDualPhos.Q8
