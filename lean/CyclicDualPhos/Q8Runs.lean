module
public import CyclicDualPhos.Q8Scale

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
def discr (s d : ℂ) := 4 + d^2*((3+s/2)^2-4)
def pack (s d a b : ℂ) (v : Port) : Port :=
  ((a+b*(3+s/2)*d)*v.1+2*b*(1+d)*v.2,2*b*(1-d)*v.1+(a-b*(3+s/2)*d)*v.2)
def center (s : ℂ) := 4+s/2
def mult (s g : ℂ) := 1+s*(center s+g)
lemma pack_step (s d : ℂ) (v : Port) :
    applyPair s d v = pack s d (1+s*center s) s v := by
  apply Prod.ext <;> simp only [applyPair,diagEntry,center,pack] <;> ring

lemma pack_mul (s d a b c e : ℂ) (v : Port) :
    pack s d a b (pack s d c e v) =
      pack s d (a*c+discr s d*b*e) (a*e+b*c) v := by
  apply Prod.ext <;> simp only [pack,discr] <;> ring

lemma run (s : ℂ) (t : ℝ) (j : Bool) (g : ℂ) (ng : g ≠ 0)
    (dg : discr s (delta t j) = g^2) (k : ℕ) (v : Port) :
    product t s (List.replicate k j) v = pack s (delta t j)
      ((mult s g^k+mult s (-g)^k)/2) ((mult s g^k-mult s (-g)^k)/(2*g)) v := by
  induction k with
  | zero => simp [product,pack]
  | succ k ih =>
    rw [List.replicate_succ]
    change applyPair s (delta t j) (product t s (List.replicate k j) v) = _
    rw [ih,pack_step,pack_mul,dg,pow_succ,pow_succ]
    congr 1 <;> unfold mult <;> field_simp <;> ring

def fourPack (s d a b : ℂ) (v : Port) :=
  pack s d a b (pack s (-d) a b (pack s (-d) a b (pack s d a b v)))

lemma outside_run (s : ℂ) (t : ℝ) (g : ℂ) (ng : g ≠ 0)
    (dg : discr s t = g^2) (k : ℕ) (v : Port) :
    product t s (outside k) v = fourPack s t
      ((mult s g^k+mult s (-g)^k)/2) ((mult s g^k-mult s (-g)^k)/(2*g)) v := by
  have a := run s t true g ng (by simpa [delta] using dg) k
  have b := run s t false g ng (by simpa [delta,discr] using dg) k
  have app (w u : List Bool) (x : Port) :
      product t s (w++u) x = product t s w (product t s u x) := by
    simp [product,List.foldr_append]
  unfold outside
  rw [two_mul,List.replicate_add]
  simp only [app,a,b,fourPack,delta,ite_true,Bool.false_eq_true,ite_false,Complex.ofReal_neg]

def cr (u v : Port) := u.1*v.2-v.1*u.2
lemma pack_cr (s d a b : ℂ) (u v : Port) :
    cr (pack s d a b u) (pack s d a b v) = (a^2-discr s d*b^2)*cr u v := by
  unfold cr pack discr
  ring

def evenPart (s d a b : ℂ) := 4*(2*a*b)*(a^2+b^2*(8-discr s d))
def oddPart (a b : ℂ) := 32*(2*a*b)*b^2

set_option maxHeartbeats 1600000 in
lemma pack_test (s d a b Y : ℂ) :
    detTest Y (fourPack s d a b (1,0)) (fourPack s d a b (0,1)) =
    Y*(a^2-discr s d*b^2)^4+(Y+1)*evenPart s d a b+(Y-1)*d*oddPart a b-1 := by
  have f : (fourPack s d a b (0,1)).1 = evenPart s d a b + d*oddPart a b := by
    simp only [fourPack,pack,evenPart,oddPart,discr]
    ring
  have g : (fourPack s d a b (1,0)).2 = evenPart s d a b - d*oddPart a b := by
    simp only [fourPack,pack,evenPart,oddPart,discr]
    ring
  have q : cr (fourPack s d a b (1,0)) (fourPack s d a b (0,1)) =
      (a^2-discr s d*b^2)^4 := by
    simp only [fourPack,pack_cr,show discr s (-d)=discr s d by simp [discr]]
    simp [cr]
    ring
  change Y*(cr _ _ + _) + _ - 1 = _
  rw [q,f,g]
  ring
end CyclicDualPhos.Q8
