# newton-lean-central-force

**Proved:** in a smooth planar motion, equal areas in equal times about a fixed point (equivalently, constant `r × r′`) forces `r × r″ = 0` at every time, so the acceleration is `k(t)·r(t)` wherever `r(t) ≠ 0` (Principia, Book I, Proposition 2); and a central acceleration gives constant `r × r′` and a swept area linear in time (Proposition 1, restated in the same vocabulary).

**Not shown:** Lean checks the steps, not the definitions, premises or data. That `A′ = (r × r′)/2` is the area is an assumption here, nothing proves a real orbit satisfies the hypotheses, and Newton's own proof (triangles and a limit of polygons) is not formalized.

## Theorems (`NewtonCentralForce/Principia.lean`)

| Name | Says |
|---|---|
| `angMom_const_of_central` | Prop 1: central acceleration at every `t` ⇒ `r × r′` constant |
| `area_linear_of_central`, `equal_areas_of_central` | Prop 1, area form: `A t = A 0 + (L 0 / 2)·t`; equal times sweep equal areas |
| `central_of_crossAcc_eq_zero` | off the origin, `r × r″ = 0` ⇒ `r″ = k·r`, `k = (r·r″)/|r|²` |
| `central_of_angMom_const` | **Prop 2**, on an open interval: `r × r′` constant ⇒ `r × r″ = 0`, and `r″ = k·r` where `r ≠ 0` |
| `central_of_equal_areas` | **Prop 2**, areas form: `A(s+h) − A(s) = A(t+h) − A(t)` for all `s, t, h` ⇒ `r × r′` constant, `r × r″ = 0`, central where `r ≠ 0` |
| `equal_areas_iff_central` | equal areas in equal times ⇔ `r × r″ = 0` for all `t` |

Vocabulary: `x y : ℝ → ℝ` are the coordinates, `deriv` is Mathlib's derivative, `angMom = x·y′ − y·x′`, `crossAcc = x·y″ − y·x″`. `IsAreaRate x y A` assumes `HasDerivAt A (angMom x y t / 2) t` for every `t`.

`axioms.txt` has the `#print axioms` output for each main theorem. All seven depend on `[propext, Classical.choice, Quot.sound]` (real analysis in Mathlib). No `sorry`. `compile-output.txt` is the `lake build` log (exit code 0).

## Relation to existing work

Proposition 1 (interval form, via the mean value theorem, plus the pointwise converse `central_of_cross`) is already in [house-lean-builds](https://github.com/drewarrowood/house-lean-builds), `HouseLeanBuilds/Newton/PrincipiaI1.lean`, by Newton with Émilie du Châtelet. This repository does not import it. It adds the global converse, the area function `A`, and the equivalence above.

## How Newton's proof runs

Wording below in quotation marks is from Motte's translation as transcribed on Wikisource ([1846 edition, Book I Section II](https://en.wikisource.org/wiki/The_Mathematical_Principles_of_Natural_Philosophy_(1846)/BookI-II)), fetched 5 Dec 2026. The rest is my paraphrase.

Proposition II, Theorem II, in Motte: "Every body that moves in any curve line described in a plane, and by a radius, drawn to a point either immovable, or moving forward with an uniform rectilinear motion, describes about that point areas proportional to the times, is urged by a centripetal force directed to that point."

Case 1, as quoted: the force that turns the body off its rectilinear course and makes it describe, "in equal times, the equal least triangles SAB, SBC, SCD, &c., about the immovable point S (by Prop. XL. Book 1, Elem. and Law II), acts in the place B, according to the direction of a line parallel to c C, that is, in the direction of the line BS". Paraphrase: Proposition 1's construction run backwards. Equal triangles on the same base with equal areas lie between the same parallels, which puts the deflection `Cc` parallel to `BS`; Law II then says the impulse at B points along `BS`. Newton then lets the triangles shrink to the least. Case 2 extends to a centre moving uniformly, by Corollary 5 of the Laws.

The Lean file replaces the polygon with a derivative: `d/dt (r × r′) = r × r″`, and "the impulse points along `BS`" becomes `r × r″ = 0`.

## Build

Lean 4.34.1, Mathlib `v4.34.1` (see `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

```
lake exe cache get   # optional, fetches Mathlib binaries
lake build
```
