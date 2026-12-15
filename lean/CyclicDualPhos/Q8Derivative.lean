module
public import CyclicDualPhos.Q8Smooth
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex Filter Topology

def gain : ℝ := damp+32*drive
lemma pg : 0 < gain := coefficient_positive

lemma mainP : HasDerivAt (fun p => mainExp p z0) (-(35/2)*z0^2) 0 := by
  let f := fun p : ℂ => z0*(center (p*z0)+2)
  have df : HasDerivAt f (z0^2/2) 0 := by
    unfold f center
    convert (((((hasDerivAt_id' (0:ℂ)).mul_const z0).div_const 2).const_add 4).add_const 2).const_mul z0 using 1
    ring
  have dl0 : HasDerivAt lg (-(1/2)) ((0:ℂ)*f 0) := by rw [zero_mul]; exact lg_der
  have dg : HasDerivAt (fun p => p*f p) (f 0) 0 := by
    simpa using! (hasDerivAt_id' (0:ℂ)).mul df
  have dl := dl0.comp 0 dg
  have w := (df.mul dl).cexp
  have e : f 0 = z0*6 := by unfold f center; ring
  convert w using 1
  · rfl
  simp only [Function.comp_apply, Pi.mul_apply,zero_mul,lg_zero,mul_one,e,exp_one]
  ring

lemma deriv_prod_zero {x c : ℂ} {f g : ℂ → ℂ} (a : HasDerivAt f c x)
    (b : DifferentiableAt ℂ g x) (h : f x = 0) :
    HasDerivAt (fun y => f y*g y) (c*g x) x := by
  simpa [h] using! a.mul b.hasDerivAt

lemma corrAt : corr 0 z0 = 32*z0*(Complex.I*(Real.sqrt 3:ℂ)/2*E) := by
  rw [corr,odd_at,show ret 0 z0=z0 by simp [ret,slopeLog,center]]

lemma coeff_id : -(35/2)*z0^2*E+corr 0 z0 = -(6*E)*(gain:ℂ) := by
  rw [corrAt]
  unfold gain drive damp z0
  push_cast
  have p : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma derivativeP :
    HasDerivAt (fun p => chart p 0 0 z0) (-(6*E)*(gain:ℂ)) 0 := by
  have d : AnalyticAt ℂ (fun p => part p z0 (-2)) 0 :=
    part_analytic analyticAt_id analyticAt_const analyticAt_const rfl
  have f : AnalyticAt ℂ (fun p => part p z0 2) 0 :=
    part_analytic analyticAt_id analyticAt_const analyticAt_const rfl
  have r : AnalyticAt ℂ (fun p => ret p z0) 0 := by
    have h : AnalyticAt ℂ (fun p => z0*center (p*z0)) 0 := by unfold center; fun_prop
    exact (slope_analytic analyticAt_id h rfl).div_const
  have u : AnalyticAt ℂ (fun p => corr p z0) 0 := by
    unfold corr oddPart halfA halfB
    fun_prop
  have b := deriv_prod_zero (mainP.sub_const 1)
    (g:=fun p => part p z0 (-2)^4+1)
    ((d.differentiableAt.pow 4).add_const 1) (by simp)
  have k := deriv_prod_zero (hasDerivAt_id' (0:ℂ)) u.differentiableAt rfl
  rw [← coeff_id]
  have l := b.add k
  rw [show (fun p => chart p 0 0 z0) = fun p => (mainExp p z0-1)*
     (part p z0 (-2)^4+1)+p*corr p z0 from funext (fun p => on_line p z0)]
  simpa [part_low,unity] using! l

lemma derivativeZ : HasDerivAt (fun z => chart 0 0 0 z) (6*E) z0 := by
  have e : (fun z => mainExp 0 z) = fun z => Complex.exp (z*6) := by
    funext z
    norm_num [mainExp,slopeLog,center]
  have d : HasDerivAt (fun z => mainExp 0 z) 6 z0 := by
    rw [e]
    simpa [exp_one] using ((hasDerivAt_id' z0).mul_const 6).cexp
  have a : AnalyticAt ℂ (fun z => part 0 z (-2)) z0 :=
    part_analytic analyticAt_const analyticAt_id analyticAt_const rfl
  have b := deriv_prod_zero (d.sub_const 1) (g:=fun z => part 0 z (-2)^4+1)
    ((a.differentiableAt.pow 4).add_const 1) (by simp)
  simpa only [on_line,zero_mul,add_zero,part_low,unity] using! b

def df := fderiv ℂ equation origin
lemma df_p : df ((1,0,0),0) = -(6*E)*(gain:ℂ) := by
  have a : HasDerivAt (fun p : ℂ => (((p,0,0):Params),z0)) ((1,0,0),0) 0 := ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) ((0,0):ℂ × ℂ))).prodMk
    (hasDerivAt_const (0:ℂ) z0)
  have b : HasFDerivAt equation df (((0,0,0):Params),z0) := smooth.hasStrictFDerivAt.hasFDerivAt
  exact (b.comp_hasDerivAt (f:=fun p : ℂ => (((p,0,0):Params),z0)) 0 a).unique derivativeP
lemma df_z : df (0,1) = 6*E := by
  have a : HasDerivAt (fun z : ℂ => ((0:Params),z)) (0,1) z0 := (hasDerivAt_const z0 (0:Params)).prodMk (hasDerivAt_id' z0)
  exact (smooth.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:Params),z)) z0 a).unique derivativeZ
end CyclicDualPhos.Q8
