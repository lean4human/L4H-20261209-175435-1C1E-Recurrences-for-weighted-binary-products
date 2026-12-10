import Target

/-!
Proof of the recurrences for weighted binary products.

Write `q j = 1 + α X^(2^j) + β X^(2^(j+1)) + γ X^(2^(j+2))` and `P T = ∏_{j<T} q j`.
Then `q (j+1) = expand 2 (q j)`, so `P (T+1) = expand 2 (P T) * q 0`.
Multiplying `P T` by `q T` leaves every coefficient below `2^T` unchanged, so the
coefficient of `X^n` in `P T` does not depend on `T` once `T ≥ n + 1`.
Comparing coefficients in `P (T+1) = expand 2 (P T) * q 0` at odd and even
indices gives the two recurrences. Strong induction then identifies the
coefficients with the four OEIS recurrences.
-/

open Polynomial

/-- The `j`-th factor of the weighted binary product. -/
noncomputable def wbpFactor (α β γ : ℤ) (j : ℕ) : ℤ[X] :=
  (1 : ℤ[X]) + C α * X ^ (2 ^ j) + C β * X ^ (2 ^ (j + 1)) + C γ * X ^ (2 ^ (j + 2))

/-- The product of the first `T` factors. -/
noncomputable def wbpProd (α β γ : ℤ) (T : ℕ) : ℤ[X] :=
  (Finset.range T).prod (wbpFactor α β γ)

theorem wbp_expand_X_pow (k : ℕ) :
    expand ℤ 2 ((X : ℤ[X]) ^ 2 ^ k) = X ^ 2 ^ (k + 1) := by
  rw [map_pow, Polynomial.expand_X, ← pow_mul, ← pow_succ']

theorem wbpFactor_succ (α β γ : ℤ) (j : ℕ) :
    expand ℤ 2 (wbpFactor α β γ j) = wbpFactor α β γ (j + 1) := by
  have e2 : j + 2 + 1 = j + 1 + 2 := by omega
  unfold wbpFactor
  rw [map_add, map_add, map_add, map_one, map_mul, map_mul, map_mul, Polynomial.expand_C,
    Polynomial.expand_C, Polynomial.expand_C, wbp_expand_X_pow, wbp_expand_X_pow,
    wbp_expand_X_pow, e2]

theorem wbpProd_succ' (α β γ : ℤ) (T : ℕ) :
    wbpProd α β γ (T + 1) = expand ℤ 2 (wbpProd α β γ T) * wbpFactor α β γ 0 := by
  unfold wbpProd
  rw [Finset.prod_range_succ', map_prod]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => (wbpFactor_succ α β γ j).symm)

/-- Multiplying by the `T`-th factor fixes the coefficients below `2 ^ T`. -/
theorem wbpProd_coeff_stable (α β γ : ℤ) (T n : ℕ) (hn : n < 2 ^ T) :
    (wbpProd α β γ (T + 1)).coeff n = (wbpProd α β γ T).coeff n := by
  have h1 : 2 ^ T ≤ 2 ^ (T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (T + 1) ≤ 2 ^ (T + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have n1 : ¬ (2 ^ T ≤ n) := by omega
  have n2 : ¬ (2 ^ (T + 1) ≤ n) := by omega
  have n3 : ¬ (2 ^ (T + 2) ≤ n) := by omega
  have hsucc : wbpProd α β γ (T + 1) = wbpProd α β γ T * wbpFactor α β γ T :=
    Finset.prod_range_succ _ _
  have hP : wbpProd α β γ (T + 1) = wbpProd α β γ T +
      C α * (wbpProd α β γ T * X ^ (2 ^ T)) + C β * (wbpProd α β γ T * X ^ (2 ^ (T + 1))) +
      C γ * (wbpProd α β γ T * X ^ (2 ^ (T + 2))) := by
    rw [hsucc]
    unfold wbpFactor
    ring
  rw [hP, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow',
    if_neg n1, if_neg n2, if_neg n3]
  ring

theorem wbpProd_coeff_stable_add (α β γ : ℤ) (T n : ℕ) (hn : n < 2 ^ T) (k : ℕ) :
    (wbpProd α β γ (T + k)).coeff n = (wbpProd α β γ T).coeff n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : n < 2 ^ (T + k) :=
      lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Nat.add_assoc, wbpProd_coeff_stable α β γ (T + k) n hk, ih]

/-- The coefficient of `X ^ n` is the same in every product of at least `n + 1` factors. -/
theorem wbpProd_coeff_eq (α β γ : ℤ) (n T : ℕ) (hT : n + 1 ≤ T) :
    (wbpProd α β γ T).coeff n = (wbpProd α β γ (n + 1)).coeff n := by
  have hn : n < 2 ^ (n + 1) := by
    have h0 : n < 2 ^ n := by
      exact Nat.lt_two_pow_self
    have h1 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨k, rfl⟩ : ∃ k, T = n + 1 + k := ⟨T - (n + 1), by omega⟩
  exact wbpProd_coeff_stable_add α β γ (n + 1) n hn k

theorem wbp_coeff_q0 (α β γ : ℤ) (P : ℤ[X]) (n : ℕ) :
    (expand ℤ 2 P * wbpFactor α β γ 0).coeff n =
      ((X : ℤ[X]) ^ 0 * expand ℤ 2 P).coeff n + α * ((X : ℤ[X]) ^ 1 * expand ℤ 2 P).coeff n +
        β * ((X : ℤ[X]) ^ 2 * expand ℤ 2 P).coeff n +
          γ * ((X : ℤ[X]) ^ 4 * expand ℤ 2 P).coeff n := by
  have hq : expand ℤ 2 P * wbpFactor α β γ 0 =
      (X : ℤ[X]) ^ 0 * expand ℤ 2 P + C α * ((X : ℤ[X]) ^ 1 * expand ℤ 2 P) +
        C β * ((X : ℤ[X]) ^ 2 * expand ℤ 2 P) + C γ * ((X : ℤ[X]) ^ 4 * expand ℤ 2 P) := by
    unfold wbpFactor
    ring
  rw [hq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

theorem wbp_cx (P : ℤ[X]) (k n j : ℕ) (hkn : k ≤ n) (hj : n - k = 2 * j) :
    ((X : ℤ[X]) ^ k * expand ℤ 2 P).coeff n = P.coeff j := by
  rw [Polynomial.coeff_X_pow_mul', if_pos hkn, hj,
    Polynomial.coeff_expand_mul' (by norm_num : 0 < 2)]

theorem wbp_cz (P : ℤ[X]) (k n : ℕ) (h : k ≤ n → ¬ 2 ∣ (n - k)) :
    ((X : ℤ[X]) ^ k * expand ℤ 2 P).coeff n = 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, Polynomial.coeff_expand (by norm_num : 0 < 2), if_neg (h hkn)]
  · rw [if_neg hkn]

theorem wbp_coeff_odd (α β γ : ℤ) (P : ℤ[X]) (m : ℕ) :
    (expand ℤ 2 P * wbpFactor α β γ 0).coeff (2 * m + 1) = α * P.coeff m := by
  rw [wbp_coeff_q0, wbp_cz P 0 (2 * m + 1) (fun _ => by omega),
    wbp_cx P 1 (2 * m + 1) m (by omega) (by omega), wbp_cz P 2 (2 * m + 1) (fun _ => by omega),
    wbp_cz P 4 (2 * m + 1) (fun _ => by omega)]
  ring

theorem wbp_coeff_even (α β γ : ℤ) (P : ℤ[X]) (s : ℕ) :
    (expand ℤ 2 P * wbpFactor α β γ 0).coeff (2 * (s + 1)) =
      P.coeff (s + 1) + β * P.coeff s + γ * (if s = 0 then 0 else P.coeff (s - 1)) := by
  rw [wbp_coeff_q0, wbp_cx P 0 (2 * (s + 1)) (s + 1) (by omega) (by omega),
    wbp_cz P 1 (2 * (s + 1)) (fun _ => by omega),
    wbp_cx P 2 (2 * (s + 1)) s (by omega) (by omega)]
  by_cases hs : s = 0
  · subst hs
    rw [wbp_cz P 4 (2 * (0 + 1)) (fun h => by omega), if_pos (rfl : (0 : ℕ) = 0)]
    ring
  · rw [wbp_cx P 4 (2 * (s + 1)) (s - 1) (by omega) (by omega), if_neg hs]
    ring

theorem wbp_W_eq (α β γ : ℤ) (t : ℕ) :
    weightedCoeff α β γ t = (X * wbpProd α β γ t).coeff t := rfl

theorem wbp_W_succ (α β γ : ℤ) (s : ℕ) :
    weightedCoeff α β γ (s + 1) = (wbpProd α β γ (s + 1)).coeff s := by
  rw [wbp_W_eq, Polynomial.coeff_X_mul]

theorem wbp_W_zero (α β γ : ℤ) : weightedCoeff α β γ 0 = 0 := by
  rw [wbp_W_eq, Polynomial.coeff_X_mul_zero]

theorem wbp_W_one (α β γ : ℤ) : weightedCoeff α β γ 1 = 1 := by
  have h := wbp_W_succ α β γ 0
  rw [wbpProd_succ' α β γ 0, wbp_coeff_q0, wbp_cx _ 0 0 0 (by omega) (by omega),
    wbp_cz _ 1 0 (fun h => by omega), wbp_cz _ 2 0 (fun h => by omega),
    wbp_cz _ 4 0 (fun h => by omega)] at h
  refine h.trans ?_
  simp [wbpProd]

theorem wbp_rec_even (α β γ : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    weightedCoeff α β γ (2 * r) = α * weightedCoeff α β γ r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e : 2 * (s + 1) = 2 * s + 1 + 1 := by ring
  rw [e, wbp_W_succ α β γ (2 * s + 1), wbp_W_succ α β γ s, wbpProd_succ' α β γ (2 * s + 1),
    wbp_coeff_odd, wbpProd_coeff_eq α β γ s (2 * s + 1) (by omega)]

theorem wbp_rec_odd (α β γ : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    weightedCoeff α β γ (2 * r + 1) = weightedCoeff α β γ (r + 1) +
      β * weightedCoeff α β γ r + γ * weightedCoeff α β γ (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, wbp_W_succ α β γ (2 * (s + 1)), wbp_W_succ α β γ (s + 1),
    wbp_W_succ α β γ s, wbpProd_succ' α β γ (2 * (s + 1)), wbp_coeff_even,
    wbpProd_coeff_eq α β γ (s + 1) (2 * (s + 1)) (by omega),
    wbpProd_coeff_eq α β γ s (2 * (s + 1)) (by omega)]
  by_cases hs : s = 0
  · subst hs
    rw [if_pos (rfl : (0 : ℕ) = 0), wbp_W_zero]
  · obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩
    rw [if_neg hs, Nat.add_sub_cancel, wbpProd_coeff_eq α β γ q (2 * (q + 1 + 1)) (by omega),
      wbp_W_succ α β γ q]

theorem wbp_eq_oeis (α β γ : ℤ) (n : ℕ) :
    weightedCoeff α β γ n = oeisRecurrence α β γ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [wbp_W_zero]
      first
        | rw [oeisRecurrence]
        | simp [oeisRecurrence]
    | 1, _ =>
      rw [wbp_W_one]
      first
        | rw [oeisRecurrence]
        | simp [oeisRecurrence]
    | n + 2, ih =>
      rw [oeisRecurrence]
      split_ifs with h
      · obtain ⟨r, hr⟩ : ∃ r, n + 2 = 2 * r := ⟨(n + 2) / 2, by omega⟩
        have hr2 : (n + 2) / 2 = r := by omega
        rw [hr2, ← ih r (by omega), hr]
        exact wbp_rec_even α β γ r (by omega)
      · obtain ⟨r, hr⟩ : ∃ r, n + 2 = 2 * r + 1 := ⟨(n + 2) / 2, by omega⟩
        have hr2 : (n + 2) / 2 = r := by omega
        rw [hr2, ← ih (r + 1) (by omega), ← ih r (by omega), ← ih (r - 1) (by omega), hr]
        exact wbp_rec_odd α β γ r (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨fun α β γ => ⟨wbp_W_zero α β γ, wbp_W_one α β γ,
    fun r hr => ⟨wbp_rec_even α β γ r hr, wbp_rec_odd α β γ r hr⟩⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    funext n
    exact wbp_eq_oeis _ _ _ n
