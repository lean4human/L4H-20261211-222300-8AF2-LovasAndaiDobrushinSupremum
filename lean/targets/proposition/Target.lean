import Mathlib

open Matrix
open scoped CStarAlgebra ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  let State :=
    {ρ : CStarMatrix (Fin 2) (Fin 2) ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}
  let traceNorm (X : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
    RCLike.re (CFC.sqrt (Xᴴ * X)).trace
  let act
      (Q : CompletelyPositiveMap (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix.symm (Q (CStarMatrix.ofMatrix X))
  let coefficient
      (Q : CompletelyPositiveMap (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ)) : ℝ :=
    sSup {ratio : ℝ | ∃ ρ σ : State, ρ ≠ σ ∧
      ratio =
        traceNorm (CStarMatrix.ofMatrix.symm (Q ρ.1) - CStarMatrix.ofMatrix.symm (Q σ.1)) /
          traceNorm (CStarMatrix.ofMatrix.symm ρ.1 - CStarMatrix.ofMatrix.symm σ.1)}
  ∀ a f : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ f → f ≤ 1 →
    sSup {value : ℝ |
      ∃ Q : CompletelyPositiveMap (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (CStarMatrix (Fin 2) (Fin 2) ℂ),
        (∀ X : CStarMatrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Q X) = Matrix.trace X) ∧
        act Q (Matrix.single 0 0 1) 0 0 = (a : ℂ) ∧
        act Q (Matrix.single 0 0 1) 1 1 = 1 - (a : ℂ) ∧
        act Q (Matrix.single 1 1 1) 0 0 = (f : ℂ) ∧
        act Q (Matrix.single 1 1 1) 1 1 = 1 - (f : ℂ) ∧
        value = coefficient Q} =
      Real.sqrt ((1 - a) * f) + Real.sqrt (a * (1 - f))
