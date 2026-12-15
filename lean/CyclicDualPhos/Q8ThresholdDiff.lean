module
public import CyclicDualPhos.Q8ThresholdData
/-! Four independent parameters separate the return asymmetry from the return length. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge
open Complex Filter Topology
abbrev Ax := ℂ × ℂ × ℂ × ℂ
def E4 (x : Ax × ℂ) := F x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2
def derive (z : ℂ) := fderiv ℂ E4 (0,z)
set_option maxHeartbeats 2400000 in
lemma smooth4 (z' : ℂ) : AnalyticAt ℂ E4 ((0:Ax),z') := by
  let origin : Ax × ℂ := (0,z')
  let p := fun x : Ax × ℂ => x.1.1
  let h := fun x : Ax × ℂ => x.1.2.1
  let t := fun x : Ax × ℂ => x.1.2.2.1
  let q := fun x : Ax × ℂ => x.1.2.2.2
  let z := fun x : Ax × ℂ => x.2
  have P : AnalyticAt ℂ p origin := ((ContinuousLinearMap.fst ℂ ℂ Params).comp (ContinuousLinearMap.fst ℂ Ax ℂ)).analyticAt _
  have H : AnalyticAt ℂ h origin := ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp ((ContinuousLinearMap.snd ℂ ℂ Params).comp (ContinuousLinearMap.fst ℂ Ax ℂ))).analyticAt _
  have T : AnalyticAt ℂ t origin := ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp ((ContinuousLinearMap.snd ℂ ℂ Params).comp (ContinuousLinearMap.fst ℂ Ax ℂ)))).analyticAt _
  have Q : AnalyticAt ℂ q origin := ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp ((ContinuousLinearMap.snd ℂ ℂ Params).comp (ContinuousLinearMap.fst ℂ Ax ℂ)))).analyticAt _
  have Z : AnalyticAt ℂ z origin := (ContinuousLinearMap.snd ℂ Ax ℂ).analyticAt _
  let g := fun x : Ax × ℂ => gap (p x*z x) (t x)
  let a := fun x : Ax × ℂ => halfA (p x) (z x) (g x)
  let b := fun x : Ax × ℂ => halfB (p x) (z x) (g x)
  let r := fun x : Ax × ℂ => ret (p x) (z x)
  have D : AnalyticAt ℂ (fun y => discr (p y*z y) (t y)) origin := by
    unfold discr; fun_prop
  have G : AnalyticAt ℂ g origin := by
    have q := (D.div_const (c:=4)).clog (by norm_num [p,t,z,origin,discr])
    exact analyticAt_const.mul (analyticAt_cexp.comp (q.div_const (c:=2)))
  have u := part_analytic P Z G rfl
  have v := part_analytic P Z G.neg rfl
  have A : AnalyticAt ℂ a origin := (u.add v).div_const (c:=2)
  have B : AnalyticAt ℂ b origin := (u.sub v).div (analyticAt_const.mul G)
    (mul_ne_zero (by norm_num) (gap_ne _ _))
  have R : AnalyticAt ℂ r origin := by
    have k : AnalyticAt ℂ (fun y => z y*center (p y*z y)) origin := by
      unfold center; fun_prop
    exact (slope_analytic P k rfl).div_const (c:=4)
  have X : AnalyticAt ℂ ex (h origin*r origin) := by
    rw [show h origin = 0 by rfl,zero_mul]; exact aex
  have XX : AnalyticAt ℂ (fun y => ex (h y*r y)) origin := X.comp (f := h*r) (H.mul R)
  have Y : AnalyticAt ℂ (fun y => Complex.exp (h y*r y)) origin :=
    analyticAt_cexp.comp (H.mul R)
  change AnalyticAt ℂ (fun y => Complex.exp (h y*r y) *
    (a y^2-discr (p y*z y) (t y)*b y^2)^4+
    (Complex.exp (h y*r y)+1)*evenPart (p y*z y) (t y) (a y) (b y)+
    32*p y*r y*ex (h y*r y)*oddPart (a y) (b y)-1 +
    (q y-32*p y)*(r y*ex (h y*r y)*oddPart (a y) (b y))) origin
  unfold evenPart oddPart
  fun_prop

def band (p z a : ℂ) := Complex.exp (slopeLog p (z*((a+p*z/2))))
lemma bands (p z q : ℂ) : F p 0 0 q z =
    (band p z 6-1)*(band p z 2+1)+q*fac p 0 0 z := by
  have l : part p z (-2)^4 = band p z 2 := by
    rw [part, ← Complex.exp_nat_mul,band]
    congr 1
    rw [show center (p*z)+ -2=2+p*z/2 by unfold center;ring]
    push_cast;ring
  have m : mainExp p z = band p z 6 := by
    unfold mainExp band
    rw [show center (p*z)+2=6+p*z/2 by unfold center;ring]
  unfold F
  rw [on_line,l,m]
  simp only [fac,gap_zero,corr,zero_mul,ex_zero]
  ring
lemma band0 (a z : ℂ) : band 0 z a = Complex.exp (z*a) := by
  simp [band,slopeLog]
lemma line0 (z : ℂ) : E4 (0,z) = spec z := by
  change F 0 0 0 0 z = _
  simp [bands,band0,spec,pos,neg]
lemma bandP (z a : ℂ) : HasDerivAt (fun p => band p z a)
    (((1-a^2)/2)*z^2*Complex.exp (z*a)) 0 := by
  let f := fun p : ℂ => z*(a+p*z/2)
  have df : HasDerivAt f (z^2/2) 0 := by
    unfold f
    convert (((((hasDerivAt_id' (0:ℂ)).mul_const z).div_const 2).const_add a).const_mul z) using 1
    ring
  have dl : HasDerivAt lg (-(1/2)) ((0:ℂ)*f 0) := by rw [zero_mul]; exact lg_der
  have dg : HasDerivAt (fun p => p*f p) (f 0) 0 := by
    simpa using! (hasDerivAt_id' (0:ℂ)).mul df
  have e : f 0 = z*a := by unfold f;ring
  convert (df.mul (dl.comp 0 dg)).cexp using 1
  · rfl
  simp only [Function.comp_apply,Pi.mul_apply,zero_mul,lg_zero,mul_one,e]
  ring

lemma dP (z : ℂ) : derive z ((1,0,0,0),0) = dp z := by
  have a : HasDerivAt (fun p : ℂ => (((p,0,0,0):Ax),z)) ((1,0,0,0),0) 0 :=
    ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) ((0,0,0):Params))).prodMk
      (hasDerivAt_const _ z)
  have b : HasFDerivAt E4 (derive z) (((0,0,0,0):Ax),z) := (smooth4 z).hasStrictFDerivAt.hasFDerivAt
  apply (b.comp_hasDerivAt (f:=fun p : ℂ => (((p,0,0,0):Ax),z)) 0 a).unique
  change HasDerivAt (fun p => F p 0 0 0 z) (dp z) 0
  simp only [bands,zero_mul,add_zero]
  convert ((bandP z 6).sub_const 1).mul ((bandP z 2).add_const 1) using 1
  simp only [band0,dp,pos,neg]
  ring

lemma dZ (z : ℂ) : derive z (0,1) = dz z := by
  have a : HasDerivAt (fun u : ℂ => ((0:Ax),u)) (0,1) z :=
    (hasDerivAt_const z (0:Ax)).prodMk (hasDerivAt_id' z)
  have b : HasFDerivAt E4 (derive z) (0,z) := (smooth4 z).hasStrictFDerivAt.hasFDerivAt
  apply (b.comp_hasDerivAt (f:=fun u : ℂ => ((0:Ax),u)) z a).unique
  change HasDerivAt (fun u => E4 (0,u)) (dz z) z
  simp only [line0,spec,pos,neg]
  convert ((((hasDerivAt_id' z).mul_const 6).cexp).sub_const 1).mul
    ((((hasDerivAt_id' z).mul_const 2).cexp).add_const 1) using 1
  simp only [dz,pos,neg]
  ring

lemma dQ (z : ℂ) : derive z ((0,0,0,1),0) = z*odd z := by
  have a : HasDerivAt (fun q : ℂ => (((0,0,0,q):Ax),z)) ((0,0,0,1),0) 0 :=
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk
      ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))))).prodMk (hasDerivAt_const (0:ℂ) z)
  have b : HasFDerivAt E4 (derive z) (((0,0,0,0):Ax),z) := (smooth4 z).hasStrictFDerivAt.hasFDerivAt
  apply (b.comp_hasDerivAt (f:=fun q : ℂ => (((0,0,0,q):Ax),z)) 0 a).unique
  change HasDerivAt (fun q => F 0 0 0 q z) (z*odd z) 0
  simp only [F]
  have eq : fac 0 0 0 z = z*odd z := by simp [fac,ret,slopeLog,center,odd]
  rw [← eq]
  simpa using! (((hasDerivAt_id' (0:ℂ)).mul_const (fac 0 0 0 z)).const_add (chart 0 0 0 z))
end CyclicDualPhos.Q8.Edge
