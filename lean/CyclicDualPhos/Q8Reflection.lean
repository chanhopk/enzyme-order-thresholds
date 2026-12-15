module
public import CyclicDualPhos.Q8Chart
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex
open scoped ComplexConjugate
private lemma conj2 : conj (2:ℂ) = 2 := by apply Complex.ext <;> norm_num
private lemma conj4 : conj (4:ℂ) = 4 := by apply Complex.ext <;> norm_num
private lemma conj8 : conj (8:ℂ) = 8 := by apply Complex.ext <;> norm_num
attribute [local simp] conj2 conj4 conj8

def reflectForm (g u v Y : ℂ) :=
  let a := (u+v)/2
  let b := (u-v)/(2*g)
  Y*(u*v)^4+(Y+1)*(4*(2*a*b)*(a^2+b^2*(8-g^2)))-1

lemma reflect_inv (g u v Y : ℂ) (hg : g ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (hy : Y ≠ 0) (h : reflectForm g u v Y = 0) :
    reflectForm g u⁻¹ v⁻¹ Y⁻¹ = 0 := by
  have e : reflectForm g u⁻¹ v⁻¹ Y⁻¹ * (Y*(u*v)^4) = -reflectForm g u v Y := by
    unfold reflectForm
    dsimp only
    field_simp
    ring
  exact (mul_eq_zero.mp (e.trans (by rw [h,neg_zero]))).resolve_right (by positivity)

lemma real_gap (t : ℝ) : conj (gap 0 t) = gap 0 t ∧ discr 0 t ≠ 0 := by
  have a : discr 0 t / 4 = (((4+5*t^2)/4:ℝ):ℂ) := by
    unfold discr; push_cast; ring
  constructor
  · unfold gap
    rw [a,← Complex.ofReal_log (by positivity),map_mul,← Complex.exp_conj]
    simp
  · have hn : discr 0 t / 4 ≠ 0 := by rw [a]; exact_mod_cast
      (show (4+5*t^2)/4 ≠ (0:ℝ) by positivity)
    exact fun h => hn (by rw [h,zero_div])

lemma at_zero (h t : ℝ) (z : ℂ) :
    chart 0 h t z = reflectForm (gap 0 t)
      (Complex.exp (z*(4+gap 0 t)/4)) (Complex.exp (z*(4-gap 0 t)/4))
      (Complex.exp (h*z)) := by
  have k := gap_ne 0 t
  have j := (gap_sq (real_gap t).2).symm
  have p (a b : ℂ) : ((a+b)/2)^2 - discr 0 t*((a-b)/(2*gap 0 t))^2 = a*b := by
    rw [j]; field_simp; ring
  have e : ret 0 z = z := by simp [ret,slopeLog,center]
  simp only [chart,zero_mul,e,halfA,halfB,p,evenPart,mul_zero,add_zero]
  simp only [part,center,slopeLog,zero_mul,lg_zero,mul_one,zero_div,add_zero,
    ← sub_eq_add_neg,reflectForm,j]

lemma reflection (h t : ℝ) (z : ℂ) (a : chart 0 h t z = 0) :
    chart 0 h t (-conj z) = 0 := by
  rw [at_zero] at a ⊢
  have r := congrArg (starRingEnd ℂ) a
  have k := (real_gap t).1
  have e (g : ℂ) (hg : conj g = g) :
      Complex.exp (-conj z*g/4) = (conj (Complex.exp (z*g/4)))⁻¹ := by
    rw [← Complex.exp_conj,← Complex.exp_neg]
    simp [hg,neg_div]
  have u := e (4+gap 0 t) (by simp [k])
  have v := e (4-gap 0 t) (by simp [k])
  rw [u,v,show Complex.exp (h*(-conj z)) = (conj (Complex.exp (h*z)))⁻¹ by
    rw [← Complex.exp_conj,← Complex.exp_neg]; simp]
  apply reflect_inv _ _ _ _ (gap_ne _ _) (by simp) (by simp) (by simp)
  simpa [reflectForm,k] using r
end CyclicDualPhos.Q8
