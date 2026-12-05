import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Principia, Book I, Proposition 2 (the converse of Proposition 1), in calculus

Isaac Newton's Proposition 1 says: under a central force, the areas swept by
the radius are proportional to the times. Proposition 2 says the converse:
a body that sweeps areas proportional to the times about a point is acted on
by a force directed to that point. This file proves a modern, smooth
version of both, in one vocabulary.

Proposition 1 in a different vocabulary, on an open interval and through the
mean value theorem, is already built in
`drewarrowood/house-lean-builds` (`HouseLeanBuilds/Newton/PrincipiaI1.lean`,
by Newton with Émilie du Châtelet). That file also has the pointwise
converse `central_of_cross`. What is new here is the global converse
(constant angular momentum, or equal areas in equal times, gives a central
acceleration at every point of the motion away from the centre) and the area
function `A` itself.

## Setting

A planar motion is `x, y : ℝ → ℝ`, the position `r(t) = (x t, y t)`. `deriv` is
Mathlib's derivative. For the cross product `(p, q) × (u, v) = p v − q u`:

* `angMom x y t = r × r′ = x y′ − y x′`;
* `crossAcc x y t = r × r″ = x y″ − y x″`;
* `CentralAt x y t`: there is a real `k` with `r″(t) = k · r(t)`.

An area function `A : ℝ → ℝ` is *assumed* to satisfy `A′(t) = angMom t / 2`
(`IsAreaRate`). That is the sector-area convention `dA = ½ (x dy − y dx)`.
It is a hypothesis, not a theorem about Jordan measure.

## Main theorems

* `angMom_const_of_central` and `area_linear_of_central` (Proposition 1):
  if the acceleration is central at every `t`, then `angMom` is constant and
  `A t = A 0 + (angMom 0 / 2) · t`.
* `central_of_angMom_const` (Proposition 2, constant-`L` form): on an open
  interval, if `angMom` is constant then `crossAcc = 0`; and wherever the
  position is not the origin, the acceleration is `k(t) · r(t)` with
  `k = (r · r″) / |r|²`.
* `central_of_equal_areas` (Proposition 2, areas form): if equal
  time-steps sweep equal areas, `A(s+h) − A(s) = A(t+h) − A(t)` for all
  `s, t, h`, then `angMom` is constant, `crossAcc = 0` everywhere, and the
  acceleration is central wherever `r ≠ 0`.
* `equal_areas_iff_central`: for such a motion, equal areas in equal times
  holds exactly when `r × r″ = 0` at every time.

## What is not shown

* Newton's proof is geometric: equal triangles in equal times, a central impulse
  at each corner, and a limit of polygons. None of that is here. This is
  the calculus statement, not a reconstruction of his triangles or of
  Lemma I.
* Where `r(t) = 0` nothing follows about the acceleration, since `r × r″ = 0`
  holds trivially there.
* Planarity (Proposition 1's other clause), a centre moving uniformly
  (Case 2), resisting media (Corollaries 1 and 2), and impulsive forces.
* That `A′ = L/2` is the area. It is assumed.
* That any real motion satisfies the hypotheses. Lean checks the steps.
  It does not check the definitions, the premises or the data.
-/

open Set Filter Topology

noncomputable section

namespace NewtonCentralForce

/-- Pointwise twice differentiability: the coordinates and their first
derivatives are differentiable at `t`. -/
structure TwiceDiffAt (x y : ℝ → ℝ) (t : ℝ) : Prop where
  dx : DifferentiableAt ℝ x t
  dy : DifferentiableAt ℝ y t
  dvx : DifferentiableAt ℝ (deriv x) t
  dvy : DifferentiableAt ℝ (deriv y) t

/-- The acceleration at `t` is a real multiple of the position. -/
def CentralAt (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ k : ℝ, deriv (deriv x) t = k * x t ∧ deriv (deriv y) t = k * y t

/-- `r × r′`, the 2D cross product of position and velocity. -/
def angMom (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * deriv y t - y t * deriv x t

/-- `r × r″`, the 2D cross product of position and acceleration. -/
def crossAcc (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * deriv (deriv y) t - y t * deriv (deriv x) t

/-- `A` is an area function: its rate is half the angular momentum. Assumed. -/
def IsAreaRate (x y A : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt A (angMom x y t / 2) t

/-! ### The derivative of `r × r′` -/

theorem hasDerivAt_angMom {x y : ℝ → ℝ} {t : ℝ} (h : TwiceDiffAt x y t) :
    HasDerivAt (angMom x y) (crossAcc x y t) t := by
  have hx := h.dx.hasDerivAt
  have hy := h.dy.hasDerivAt
  have hvx := h.dvx.hasDerivAt
  have hvy := h.dvy.hasDerivAt
  have key := (hx.mul hvy).sub (hy.mul hvx)
  have e : (deriv x t * deriv y t + x t * deriv (deriv y) t) -
      (deriv y t * deriv x t + y t * deriv (deriv x) t) = crossAcc x y t := by
    unfold crossAcc; ring
  rw [e] at key
  exact key

theorem deriv_angMom {x y : ℝ → ℝ} {t : ℝ} (h : TwiceDiffAt x y t) :
    deriv (angMom x y) t = crossAcc x y t :=
  (hasDerivAt_angMom h).deriv

/-! ### Proposition 1 -/

/-- Central acceleration makes `r × r″` vanish. -/
theorem crossAcc_eq_zero_of_central {x y : ℝ → ℝ} {t : ℝ} (h : CentralAt x y t) :
    crossAcc x y t = 0 := by
  obtain ⟨k, hx, hy⟩ := h
  unfold crossAcc
  rw [hx, hy]; ring

/-- **Proposition 1.** If the acceleration is central at every time, then
`r × r′` is constant. -/
theorem angMom_const_of_central {x y : ℝ → ℝ}
    (h2 : ∀ t, TwiceDiffAt x y t) (hc : ∀ t, CentralAt x y t) (s t : ℝ) :
    angMom x y s = angMom x y t := by
  apply is_const_of_deriv_eq_zero
  · intro u; exact (hasDerivAt_angMom (h2 u)).differentiableAt
  · intro u; rw [deriv_angMom (h2 u)]; exact crossAcc_eq_zero_of_central (hc u)

/-- If `A′ = L/2` and `L` is constant, then `A` is affine in `t`. -/
theorem area_affine_of_angMom_const {x y A : ℝ → ℝ} (hA : IsAreaRate x y A)
    (hL : ∀ s t, angMom x y s = angMom x y t) (t : ℝ) :
    A t = A 0 + angMom x y 0 / 2 * t := by
  have hgd : ∀ u, HasDerivAt (fun v => A v - angMom x y 0 / 2 * v) 0 u := by
    intro u
    have h1 : HasDerivAt (fun v => A v - angMom x y 0 / 2 * v)
        (angMom x y u / 2 - angMom x y 0 / 2 * 1) u :=
      (hA u).sub ((hasDerivAt_id u).const_mul (angMom x y 0 / 2))
    have e : angMom x y u / 2 - angMom x y 0 / 2 * 1 = 0 := by
      rw [hL u 0]; ring
    rwa [e] at h1
  have := is_const_of_deriv_eq_zero (f := fun v => A v - angMom x y 0 / 2 * v)
    (fun u => (hgd u).differentiableAt) (fun u => (hgd u).deriv) t 0
  linarith

/-- **Proposition 1, area form.** Under a central acceleration the swept area
is a linear function of time: `A t = A 0 + (L 0 / 2) · t`. -/
theorem area_linear_of_central {x y A : ℝ → ℝ}
    (h2 : ∀ t, TwiceDiffAt x y t) (hc : ∀ t, CentralAt x y t)
    (hA : IsAreaRate x y A) (t : ℝ) :
    A t = A 0 + angMom x y 0 / 2 * t :=
  area_affine_of_angMom_const hA (angMom_const_of_central h2 hc) t

/-- **Proposition 1, in Newton's words**: equal times, equal areas. -/
theorem equal_areas_of_central {x y A : ℝ → ℝ}
    (h2 : ∀ t, TwiceDiffAt x y t) (hc : ∀ t, CentralAt x y t)
    (hA : IsAreaRate x y A) (t h : ℝ) :
    A (t + h) - A t = angMom x y 0 / 2 * h := by
  rw [area_linear_of_central h2 hc hA (t + h), area_linear_of_central h2 hc hA t]
  ring

/-! ### Proposition 2 -/

/-- Off the origin, `r × r″ = 0` gives `r″ = k · r` with `k = (r · r″) / |r|²`. -/
theorem central_of_crossAcc_eq_zero {x y : ℝ → ℝ} {t : ℝ}
    (hcross : crossAcc x y t = 0) (hr : x t ^ 2 + y t ^ 2 ≠ 0) :
    CentralAt x y t := by
  unfold crossAcc at hcross
  refine ⟨(x t * deriv (deriv x) t + y t * deriv (deriv y) t) / (x t ^ 2 + y t ^ 2),
    ?_, ?_⟩
  · field_simp
    linear_combination (-(y t)) * hcross
  · field_simp
    linear_combination (x t) * hcross

/-- `r ≠ 0` in the form used above. -/
theorem sq_add_sq_ne_zero_of_ne {x y : ℝ → ℝ} {t : ℝ}
    (h : x t ≠ 0 ∨ y t ≠ 0) : x t ^ 2 + y t ^ 2 ≠ 0 := by
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    have := sq_nonneg (y t)
    positivity
  · have := sq_pos_of_ne_zero h
    have := sq_nonneg (x t)
    positivity

/-- **Proposition 2, constant-`L` form.** On an open interval, if `r × r′` is
constant and the motion is twice differentiable, then `r × r″ = 0`, and at
every time where `r ≠ 0` the acceleration is `k · r`. -/
theorem central_of_angMom_const {x y : ℝ → ℝ} {a b : ℝ}
    (h2 : ∀ t ∈ Ioo a b, TwiceDiffAt x y t)
    (hL : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, angMom x y s = angMom x y t) :
    (∀ t ∈ Ioo a b, crossAcc x y t = 0) ∧
    (∀ t ∈ Ioo a b, (x t ≠ 0 ∨ y t ≠ 0) → CentralAt x y t) := by
  have hz : ∀ t ∈ Ioo a b, crossAcc x y t = 0 := by
    intro t ht
    have hev : angMom x y =ᶠ[𝓝 t] fun _ => angMom x y t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hL s hs t ht
    rw [← deriv_angMom (h2 t ht), hev.deriv_eq]
    simp
  exact ⟨hz, fun t ht hr =>
    central_of_crossAcc_eq_zero (hz t ht) (sq_add_sq_ne_zero_of_ne hr)⟩

/-- **Proposition 2, equal-areas form.** If `A′ = L/2` and equal time-steps
sweep equal areas, `A (s + h) − A s = A (t + h) − A t`, then `r × r′` is
constant, `r × r″ = 0` for all `t`, and the acceleration is central wherever
`r ≠ 0`. -/
theorem central_of_equal_areas {x y A : ℝ → ℝ}
    (h2 : ∀ t, TwiceDiffAt x y t) (hA : IsAreaRate x y A)
    (heq : ∀ s t h : ℝ, A (s + h) - A s = A (t + h) - A t) :
    (∀ s t, angMom x y s = angMom x y t) ∧
    (∀ t, crossAcc x y t = 0) ∧
    (∀ t, (x t ≠ 0 ∨ y t ≠ 0) → CentralAt x y t) := by
  have hL : ∀ s t, angMom x y s = angMom x y t := by
    -- For fixed `h`, `u ↦ A (u + h) − A u` is constant, so its derivative
    -- `L (u + h) / 2 − L u / 2` is zero.
    have step : ∀ u h : ℝ, angMom x y (u + h) = angMom x y u := by
      intro u h
      have hd : HasDerivAt (fun v => A (v + h) - A v)
          (angMom x y (u + h) / 2 - angMom x y u / 2) u :=
        ((hA (u + h)).comp_add_const u h).sub (hA u)
      have hc : (fun v => A (v + h) - A v) = fun _ => A (0 + h) - A 0 := by
        funext v; exact heq v 0 h
      rw [hc] at hd
      have := hd.unique (hasDerivAt_const u (A (0 + h) - A 0))
      linarith
    intro s t
    have := step t (s - t)
    rw [show t + (s - t) = s by ring] at this
    exact this
  have hz : ∀ t, crossAcc x y t = 0 := by
    intro t
    have := (central_of_angMom_const (a := t - 1) (b := t + 1)
      (fun u _ => h2 u) (fun s _ u _ => hL s u)).1 t
      ⟨by linarith, by linarith⟩
    exact this
  exact ⟨hL, hz, fun t hr =>
    central_of_crossAcc_eq_zero (hz t) (sq_add_sq_ne_zero_of_ne hr)⟩

/-- The two propositions together, for a motion that is twice differentiable
and has an area function: equal areas in equal times holds exactly when
`r × r″ = 0` at every time. (Off the origin, that is a central acceleration.
At the origin it is automatic, so it says nothing there.) -/
theorem equal_areas_iff_central {x y A : ℝ → ℝ}
    (h2 : ∀ t, TwiceDiffAt x y t) (hA : IsAreaRate x y A) :
    (∀ s t h : ℝ, A (s + h) - A s = A (t + h) - A t) ↔
      (∀ t, crossAcc x y t = 0) := by
  constructor
  · intro heq; exact (central_of_equal_areas h2 hA heq).2.1
  · intro hz s t h
    have hL : ∀ s t, angMom x y s = angMom x y t := by
      apply fun s t => is_const_of_deriv_eq_zero
        (fun u => (hasDerivAt_angMom (h2 u)).differentiableAt)
        (fun u => by rw [deriv_angMom (h2 u)]; exact hz u) s t
    have lin := area_affine_of_angMom_const hA hL
    rw [lin (s + h), lin s, lin (t + h), lin t]
    ring

end NewtonCentralForce

end
