module
public import CyclicDualPhos.Q8Runs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex Filter Topology

def lg := dslope (fun x : ℂ => Complex.log (1+x)) 0
def ex := dslope Complex.exp 0
lemma lg_mul (x : ℂ) : x*lg x = Complex.log (1+x) := by
  simpa [lg,smul_eq_mul] using sub_smul_dslope (fun y : ℂ => Complex.log (1+y)) 0 x
lemma ex_mul (x : ℂ) : x*ex x = Complex.exp x-1 := by
  simpa [ex,smul_eq_mul] using sub_smul_dslope Complex.exp 0 x
@[simp] lemma lg_zero : lg 0 = 1 := by
  rw [lg,dslope_same]
  simpa using (HasDerivAt.clog (((hasDerivAt_id' (0:ℂ)).const_add 1) : HasDerivAt (fun y : ℂ => 1+y) 1 0) (by simp)).deriv
@[simp] lemma ex_zero : ex 0 = 1 := by
  rw [ex,dslope_same]; simp
lemma alg : AnalyticAt ℂ lg 0 :=
  (show AnalyticAt ℂ (fun x : ℂ => Complex.log (1+x)) 0 from
    (analyticAt_const.add analyticAt_id).clog (by simp)).dslope 0
lemma aex : AnalyticAt ℂ ex 0 := (analyticAt_cexp).dslope 0

def gap (s t : ℂ) := 2*Complex.exp (Complex.log (discr s t/4)/2)
def slopeLog (p q : ℂ) := q*lg (p*q)
def part (p z g : ℂ) := Complex.exp (slopeLog p (z*(center (p*z)+g))/4)
def halfA (p z g : ℂ) := (part p z g + part p z (-g))/2
def halfB (p z g : ℂ) := (part p z g - part p z (-g))/(2*g)
def ret (p z : ℂ) := slopeLog p (z*center (p*z))/4

/-- The skew term uses ht=32p. Only this surface corresponds to physical samples. -/
def chart (p h t z : ℂ) :=
  let g := gap (p*z) t
  let a := halfA p z g
  let b := halfB p z g
  let u := ret p z
  let Y := Complex.exp (h*u)
  Y*(a^2-discr (p*z) t*b^2)^4+(Y+1)*evenPart (p*z) t a b+
    32*p*u*ex (h*u)*oddPart a b-1

lemma gap_ne (s t : ℂ) : gap s t ≠ 0 := by
  unfold gap; exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
lemma gap_sq {s t : ℂ} (a : discr s t ≠ 0) : gap s t ^ 2 = discr s t := by
  unfold gap
  rw [mul_pow,sq (Complex.exp _),← Complex.exp_add,add_halves,
    Complex.exp_log (div_ne_zero a (by norm_num))]
  ring
@[simp] lemma gap_zero (s : ℂ) : gap s 0 = 2 := by
  simp [gap,discr]

lemma power_log {p q : ℂ} {k : ℕ} (hk : (k:ℂ)*(4*p)=1) (nz : 1+p*q ≠ 0) :
    Complex.exp (slopeLog p q/4) = (1+p*q)^k := by
  rw [← Complex.exp_log nz,← Complex.exp_nat_mul]
  congr 1
  rw [← lg_mul]
  unfold slopeLog
  linear_combination -(q*lg (p*q)/4)*hk

lemma actual_chart (k m : ℕ) (p h t : ℂ) (t' : ℝ) (z : ℂ)
    (pk : (k:ℂ)*(4*p)=1) (hm : h = 4*m*p) (te : t = t') (pt : h*t = 32*p)
    (dg : discr (p*z) t ≠ 0)
    (a : mult (p*z) (gap (p*z) t) ≠ 0)
    (b : mult (p*z) (-gap (p*z) t) ≠ 0)
    (c : diagEntry (p*z) 1 ≠ 0) :
    chart p h t z = D k m t' (p*z) := by
  subst t
  let g := gap (p*z) t'
  have f (x : ℂ) (hx : mult (p*z) x ≠ 0) :
      part p z x = mult (p*z) x ^ k := by
    rw [part,mult,mul_assoc p z]
    exact power_log pk (by simpa [mult,mul_assoc] using hx)
  have dd : diagEntry (p*z) 1 = 1+p*(z*center (p*z)) := by
    unfold diagEntry center; ring
  have Y : Complex.exp (h*ret p z) = diagEntry (p*z) 1 ^ m := by
    rw [dd,← Complex.exp_log (show 1+p*(z*center (p*z)) ≠ 0 by rw [← dd]; exact c),
        ← Complex.exp_nat_mul]
    congr 1
    rw [← lg_mul,hm]
    unfold ret slopeLog
    ring
  have pw : (Complex.exp (h*ret p z)-1)*(t':ℂ) =
       32*p*ret p z*ex (h*ret p z) := by
    rw [← ex_mul,← pt]
    ring
  unfold D
  rw [outside_run _ _ _ (gap_ne _ _) (gap_sq dg).symm,outside_run _ _ _ (gap_ne _ _) (gap_sq dg).symm,
      pack_test,← Y,pw]
  unfold chart
  dsimp only [halfA,halfB]
  rw [f _ a,f _ b]
end CyclicDualPhos.Q8
