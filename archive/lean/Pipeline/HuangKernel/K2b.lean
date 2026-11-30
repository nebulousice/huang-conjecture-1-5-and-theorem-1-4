import Pipeline.HuangKernel.Defs

/-!
# Huang Conjecture 1.5, kernel step: the polynomial identity (K2b)

Printed (paper.tex, eq. `K2b`):
`(cos τ + λ sin τ) - 1 - λ sin τ cos τ = (1 - cos τ)(λ sin τ - 1)`.
-/

namespace Pipeline.HuangKernel

open Real

/-- (K2b) as a polynomial identity in real `c`, `s`, `λ`:
`(c + λ s) - 1 - λ s c = (1 - c)(λ s - 1)`. -/
theorem K2b (c s l : ℝ) : (c + l * s) - 1 - l * s * c = (1 - c) * (l * s - 1) := by
  ring

/-- (K2b) as printed, with `c = cos τ`, `s = sin τ`. -/
theorem K2b_trig (τ l : ℝ) :
    (cos τ + l * sin τ) - 1 - l * sin τ * cos τ = (1 - cos τ) * (l * sin τ - 1) :=
  K2b (cos τ) (sin τ) l

end Pipeline.HuangKernel
