module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
abbrev Port := ℂ × ℂ
def swap (v : Port) : Port := (v.2,v.1)

/-- Shared pair or a single private return site on lane one. -/
abbrev Block := Option Bool

def delta (t : ℝ) (b : Bool) : ℝ := if b then t else -t

/-- v is the complex amount perturbation, x the free substrate perturbation.
g is the sum of complex perturbations of that enzyme. The enzyme perturbation
is -g. At the reference point binding derivatives are 2/u and 4.
The first equation is multiplied by u, positive under the contrast restriction. -/
def Site (s : ℂ) (u : ℝ) (g prev x v : ℂ) : Prop :=
  u * (s*v + 2*v + 4*g) = 2*x ∧ prev - v = s*(x+v)

def Cell (t : ℝ) (s : ℂ) (b : Block) (p x v : Port) : Prop :=
  match b with
  | none => Site s 1 v.1 p.1 x.1 v.1 ∧ x.2 = 0 ∧ p.2 = v.2
  | some j => Site s (1+delta t j) (v.1+v.2) p.1 x.1 v.1 ∧
              Site s (1-delta t j) (v.1+v.2) p.2 x.2 v.2

def used (b : Block) (v : Port) : Port := if b.isSome then v else (v.1,0)
def total (v : Port) := v.1 + v.2

/-- Recursive finite list of physical variables. The second port is passed
unchanged through a private site and contributes no mass there. -/
def Chain (t : ℝ) (s : ℂ) : List Block → Port → Port → ℂ → Prop → Prop
  | [], p, v, mass, active => p = v ∧ mass = 0 ∧ (active ↔ False)
  | b::bs, p, v, mass, active =>
    ∃ x w : Port, ∃ a : ℂ, ∃ live : Prop,
      Cell t s b p x w ∧ Chain t s bs w v a live ∧
      mass = total x + total (used b w) + a ∧
      (active ↔ x ≠ 0 ∨ used b w ≠ 0 ∨ live)

def layout (m : ℕ) (w : List Bool) : List Block :=
  List.replicate m none ++ w.map some

def mode (m : ℕ) (w : List Bool) (t : ℝ) (s : ℂ) : Prop :=
  ∃ v : Port, Chain t s (layout m w) (swap v) v 0 True

def stable (m : ℕ) (w : List Bool) (t : ℝ) :=
  ∀ s : ℂ, mode m w t s → s.re < 0

def contrasts (n m : ℕ) : Set ℝ :=
  {t | 0 < t ∧ t < 1 ∧ ∃ w w' : List Bool,
    w.length = n ∧ w.count true = w.count false ∧ w.Perm w' ∧
    stable m w t ∧ ∃ s : ℂ, mode m w' t s ∧ 0 < s.re}

end CyclicDualPhos.Q8
