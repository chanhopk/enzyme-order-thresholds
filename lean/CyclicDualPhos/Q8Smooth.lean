module
public import CyclicDualPhos.Q8Jets
public import CyclicDualPhos.Q8Mixed
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex Filter Topology

lemma lg_der : HasDerivAt lg (-(1/2)) 0 := by
  have hm : (fun y : ℂ => lg y + y*deriv lg y) =ᶠ[𝓝 0] fun y => 1/(1+y) := by
    have s : ∀ᶠ y : ℂ in 𝓝 0, 1+y ∈ slitPlane :=
      (isOpen_slitPlane.eventually_mem (by simp : (1:ℂ)+0 ∈ slitPlane)).filter_mono
        (show Filter.map (fun y : ℂ => 1+y) (𝓝 0) ≤ 𝓝 (1+0:ℂ) from
          (continuousAt_const.add continuousAt_id).tendsto)
    filter_upwards [alg.eventually_analyticAt,s] with y hy a
    have f := (hasDerivAt_id' y).mul hy.differentiableAt.hasDerivAt
    have g := HasDerivAt.clog (((hasDerivAt_id' y).const_add 1) :
      HasDerivAt (fun y : ℂ => 1+y) 1 y) a
    simpa using (f.unique (g.congr_of_eventuallyEq (Eventually.of_forall lg_mul)))
  have fl := alg.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℂ)).mul alg.deriv.differentiableAt.hasDerivAt)
  have fr := (hasDerivAt_const (0:ℂ) (1:ℂ)).div
    ((hasDerivAt_id' (0:ℂ)).const_add 1) (by norm_num)
  have q := fl.unique (fr.congr_of_eventuallyEq hm)
  simp at q
  convert alg.differentiableAt.hasDerivAt using 1
  linear_combination -q/2

abbrev Params := ℂ × ℂ × ℂ
def origin : Params × ℂ := (0,z0)
def equation (x : Params × ℂ) := chart x.1.1 x.1.2.1 x.1.2.2 x.2
@[simp] lemma origin_eq : equation origin = 0 := chart_root

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : V} {p q : V → ℂ}
lemma slope_analytic (a : AnalyticAt ℂ p x) (b : AnalyticAt ℂ q x) (z : p x = 0) :
    AnalyticAt ℂ (fun y => slopeLog (p y) (q y)) x := by
  have h : AnalyticAt ℂ lg (p x*q x) := by rw [z,zero_mul]; exact alg
  exact b.mul (h.comp (f := p*q) (a.mul b))
lemma part_analytic {z g : V → ℂ} (a : AnalyticAt ℂ p x)
    (b : AnalyticAt ℂ z x) (c : AnalyticAt ℂ g x) (e : p x = 0) :
    AnalyticAt ℂ (fun y => part (p y) (z y) (g y)) x := by
  have h := slope_analytic a
    (b.mul ((analyticAt_const.add ((a.mul b).div_const (c:=2)) :
      AnalyticAt ℂ (fun y => center (p y*z y)) x).add c)) e
  exact analyticAt_cexp.comp (h.div_const (c:=4))
end

set_option maxHeartbeats 1400000 in
lemma smooth : AnalyticAt ℂ equation origin := by
  let p := fun x : Params × ℂ => x.1.1
  let h := fun x : Params × ℂ => x.1.2.1
  let t := fun x : Params × ℂ => x.1.2.2
  let z := fun x : Params × ℂ => x.2
  let g := fun x : Params × ℂ => gap (p x*z x) (t x)
  let a := fun x : Params × ℂ => halfA (p x) (z x) (g x)
  let b := fun x : Params × ℂ => halfB (p x) (z x) (g x)
  let r := fun x : Params × ℂ => ret (p x) (z x)
  have P : AnalyticAt ℂ p origin := ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℂ Params ℂ)).analyticAt _
  have H : AnalyticAt ℂ h origin := ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℂ Params ℂ))).analyticAt _
  have T : AnalyticAt ℂ t origin := ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℂ Params ℂ))).analyticAt _
  have Z : AnalyticAt ℂ z origin := (ContinuousLinearMap.snd ℂ Params ℂ).analyticAt _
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
    32*p y*r y*ex (h y*r y)*oddPart (a y) (b y)-1) origin
  unfold evenPart oddPart
  fun_prop
end CyclicDualPhos.Q8
