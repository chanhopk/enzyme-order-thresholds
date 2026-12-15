module
public import CyclicDualPhos.Q8Derivative
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex Filter Topology
open scoped ComplexConjugate

def vert := df.comp (ContinuousLinearMap.inr ℂ Params ℂ)
def undo : ℂ →L[ℂ] ℂ := (6*E)⁻¹ • ContinuousLinearMap.id ℂ ℂ
lemma vert_apply (z : ℂ) : vert z = z*(6*E) := by
  change df (0,z) = _
  rw [show ((0,z):Params × ℂ) = z • ((0,1):Params × ℂ) by simp,
    map_smul,df_z,smul_eq_mul]
lemma undo_apply (z : ℂ) : undo z = (6*E)⁻¹*z := rfl
lemma invertible : vert.IsInvertible ∧ vert.inverse = undo := by
  have h : (6:ℂ)*E ≠ 0 := mul_ne_zero (by norm_num) E_ne
  have l : vert.comp undo = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro z
    change vert (undo z) = z
    rw [vert_apply,undo_apply]; field_simp [E_ne]
  have r : undo.comp vert = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro z
    change undo (vert z) = z
    rw [undo_apply,vert_apply]; field_simp [E_ne]
  exact ⟨.of_inverse l r,ContinuousLinearMap.inverse_eq l r⟩

lemma strict_eq : HasStrictFDerivAt equation df origin := smooth.hasStrictFDerivAt

def root := strict_eq.implicitFunctionOfProdDomain invertible.1
def rootDiff : Params →L[ℂ] ℂ :=
  -(vert.inverse.comp (df.comp (ContinuousLinearMap.inl ℂ Params ℂ)))
lemma strict_root : HasStrictFDerivAt root rootDiff 0 :=
  strict_eq.hasStrictFDerivAt_implicitFunctionOfProdDomain invertible.1
lemma root_dir : rootDiff (1,0,0) = (gain:ℂ) := by
  change -(vert.inverse (df ((1,0,0),0))) = _
  rw [invertible.2,undo_apply,df_p]
  have h : (6:ℂ)*E ≠ 0 := mul_ne_zero (by norm_num) E_ne
  field_simp [E_ne]
lemma root_lim : Tendsto root (𝓝 0) (𝓝 z0) :=
  strict_eq.tendsto_implicitFunctionOfProdDomain invertible.1

lemma root_sol : ∀ᶠ x in 𝓝 (0:Params), equation (x,root x) = 0 := by
  have h : ∀ᶠ x in 𝓝 (0:Params), equation (x,root x) = equation origin :=
    strict_eq.eventually_apply_implicitFunctionOfProdDomain invertible.1
  simpa only [origin_eq] using h

abbrev RPar := ℝ × ℝ × ℝ
def args (u : RPar) : Params := (u.1,u.2.1,u.2.2)
def axis (u : RPar) : Params := (0,u.2.1,u.2.2)
lemma ta : Tendsto args (𝓝 0) (𝓝 0) := by
  have c : Continuous args := by unfold args; fun_prop
  simpa [args] using! c.continuousAt (x:=(0:RPar)) |>.tendsto
lemma tb : Tendsto axis (𝓝 0) (𝓝 0) := by
  have c : Continuous axis := by unfold axis; fun_prop
  simpa [axis] using! c.continuousAt (x:=(0:RPar)) |>.tendsto

lemma pure_axis : ∀ᶠ u : RPar in 𝓝 0, (root (axis u)).re = 0 := by
  have hz : -conj z0 = z0 := by
    have e : conj (3:ℂ) = 3 := by apply Complex.ext <;> norm_num
    simp [z0,e]
  have k : Tendsto (fun x : ℂ => -conj x) (𝓝 z0) (𝓝 z0) := by
    have c : Continuous (fun x : ℂ => -conj x) := by fun_prop
    simpa [hz] using c.continuousAt (x:=z0) |>.tendsto
  have l : Tendsto (fun u => (axis u,-conj (root (axis u)))) (𝓝 0) (𝓝 origin) :=
    tb.prodMk_nhds (k.comp (root_lim.comp tb))
  have uniq : ∀ᶠ v in 𝓝 origin, equation v = equation origin ↔ root v.1 = v.2 :=
    strict_eq.eventually_apply_eq_iff_implicitFunctionOfProdDomain invertible.1
  filter_upwards [l.eventually uniq,tb.eventually root_sol] with u hu a
  have e : root (axis u) = -conj (root (axis u)) :=
    hu.mp ((reflection u.2.1 u.2.2 _ a).trans origin_eq.symm)
  have r := congrArg Complex.re e
  rw [Complex.neg_re,Complex.conj_re] at r
  linarith

lemma root_growth : ∀ᶠ u : RPar in 𝓝 0, 0 < u.1 → 0 < (root (args u)).re := by
  have l := (hasStrictFDerivAt_iff_isLittleO.mp strict_root).bound (half_pos pg)
  filter_upwards [(ta.prodMk_nhds tb).eventually l,pure_axis] with u hu ha
  intro hp
  have k : args u-axis u = (u.1:ℂ) • ((1,0,0):Params) := by
    ext <;> simp [args,axis]
  change ‖root (args u) - root (axis u) - rootDiff (args u-axis u)‖ ≤
      gain/2 * ‖args u-axis u‖ at hu
  rw [k,map_smul,root_dir,smul_eq_mul,norm_smul] at hu
  have n : ‖((1,0,0):Params)‖ = 1 := by simp [Prod.norm_def]
  rw [n,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hu
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1
  rw [Complex.sub_re,Complex.sub_re,ha,← Complex.ofReal_mul,Complex.ofReal_re] at h
  linarith [mul_pos hp pg]
end CyclicDualPhos.Q8
