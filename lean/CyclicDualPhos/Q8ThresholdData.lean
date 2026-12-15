module
public import CyclicDualPhos.Q8Conclusion
/-! Interfaces for the two orientations. The comparison target imports only Q8Model. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge
open Complex Filter Topology
def word (k : ℕ) (b : Bool) : List Bool :=
  List.replicate k b ++ List.replicate (2*k) (!b) ++ List.replicate k b
def edge (b : Bool) : ℝ := if b then 9 * Real.pi / 16 else 3 * Real.pi / 16
def pos (z : ℂ) := Complex.exp (z*6)
def neg (z : ℂ) := Complex.exp (z*2)
def spec (z : ℂ) := (pos z-1)*(neg z+1)
def dz (z : ℂ) := (6*pos z)*(neg z+1)+(pos z-1)*(2*neg z)
def odd (z : ℂ) := oddPart (halfA 0 z 2) (halfB 0 z 2)
def dp (z : ℂ) :=
  (-(35/2)*z^2*pos z)*(neg z+1)+(pos z-1)*(-(3/2)*z^2*neg z)
def shift (z : ℂ) (u : ℝ) := (-(dp z + (u:ℂ)*z*odd z) / dz z).re
def fac (p h t z : ℂ) :=
  let g := gap (p*z) t
  let r := ret p z
  r*ex (h*r)*oddPart (halfA p z g) (halfB p z g)
def F (p h t q z : ℂ) := chart p h t z + (q-32*p)*fac p h t z
def critical (z : ℂ) := spec z = 0
def direction (b : Bool) (L : ℝ) := 4 * delta L b
end CyclicDualPhos.Q8.Edge
