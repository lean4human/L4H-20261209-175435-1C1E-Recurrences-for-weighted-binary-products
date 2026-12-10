import Mathlib

-- Coefficients of x times the weighted binary product (Corollary on products).
-- For degree t, factors with j ≥ t have all nonconstant degrees > t.
noncomputable def weightedCoeff (α β γ : ℤ) (t : ℕ) : ℤ :=
  Polynomial.coeff
    (Polynomial.X * (Finset.range t).prod (fun j =>
      (1 : Polynomial ℤ) + Polynomial.C α * Polynomial.X ^ (2^j) +
        Polynomial.C β * Polynomial.X ^ (2^(j+1)) +
        Polynomial.C γ * Polynomial.X ^ (2^(j+2)))) t

-- The four July 2019 OEIS FORMULA recurrences cited in Section 4.1.
-- For t ≥ 2, r is the half-index used by the even and odd recurrences.
def oeisRecurrence (α β γ : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let t := n + 2
    let r := t / 2
    if _even : t % 2 = 0 then
      α * oeisRecurrence α β γ r
    else
      oeisRecurrence α β γ (r + 1) + β * oeisRecurrence α β γ r +
        γ * oeisRecurrence α β γ (r - 1)
termination_by t => t
decreasing_by all_goals omega

-- Gutkovskiy, OEIS A309019 FORMULA, cited in Section 4.1.
def A309019 : ℕ → ℤ := oeisRecurrence 1 1 1

-- Gutkovskiy, OEIS A309020 FORMULA, cited in Section 4.1.
def A309020 : ℕ → ℤ := oeisRecurrence 1 1 (-1)

-- Gutkovskiy, OEIS A309021 FORMULA, cited in Section 4.1.
def A309021 : ℕ → ℤ := oeisRecurrence 1 (-1) (-1)

-- Gutkovskiy, OEIS A309022 FORMULA, cited in Section 4.1.
def A309022 : ℕ → ℤ := oeisRecurrence (-1) (-1) (-1)

def wishpool_target_prop : Prop :=
  (∀ α β γ : ℤ,
    weightedCoeff α β γ 0 = 0 ∧ weightedCoeff α β γ 1 = 1 ∧
    ∀ r : ℕ, 1 ≤ r →
      weightedCoeff α β γ (2 * r) = α * weightedCoeff α β γ r ∧
      weightedCoeff α β γ (2 * r + 1) = weightedCoeff α β γ (r + 1) +
        β * weightedCoeff α β γ r + γ * weightedCoeff α β γ (r - 1)) ∧
  weightedCoeff 1 1 1 = A309019 ∧
  weightedCoeff 1 1 (-1) = A309020 ∧
  weightedCoeff 1 (-1) (-1) = A309021 ∧
  weightedCoeff (-1) (-1) (-1) = A309022
