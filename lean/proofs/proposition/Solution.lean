import Target

theorem digits_prime_ge_seven (n : ℕ) (h : 3 ≤ n) : 7 ≤ Nat.nth Nat.Prime n := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  have hlt : Nat.nth Nat.Prime 2 < Nat.nth Nat.Prime n := hm (by omega)
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  rcases Nat.lt_or_ge (Nat.nth Nat.Prime n) 7 with h7 | h7
  · have h6 : Nat.nth Nat.Prime n = 6 := by omega
    rw [h6] at hp
    norm_num at hp
  · exact h7

theorem digits_prime_res (n : ℕ) (h : 3 ≤ n) :
    Nat.nth Nat.Prime n % 2 = 1 ∧ Nat.nth Nat.Prime n % 5 ≠ 0 := by
  have h7 := digits_prime_ge_seven n h
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  constructor
  · by_contra hc
    have hd : 2 ∣ Nat.nth Nat.Prime n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  · intro hc
    have hd : 5 ∣ Nat.nth Nat.Prime n := Nat.dvd_of_mod_eq_zero hc
    rcases hp.eq_one_or_self_of_dvd 5 hd with h' | h' <;> omega

theorem digits_step_table : ∀ x ∈ [10, 30, 70, 90, 110, 130, 170, 190], ∀ y : Fin 200,
    y.val % 2 = 1 → y.val % 5 ≠ 0 →
      x * y.val % 200 ∈ [10, 30, 70, 90, 110, 130, 170, 190] := by
  decide +kernel

theorem digits_inv (n : ℕ) (h : 3 ≤ n) :
    (Finset.range n).prod (Nat.nth Nat.Prime) % 200 ∈ [10, 30, 70, 90, 110, 130, 170, 190] := by
  induction n, h using Nat.le_induction with
  | base =>
    simp [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ k hk ih =>
    rw [Finset.prod_range_succ, Nat.mul_mod]
    obtain ⟨h1, h2⟩ := digits_prime_res k hk
    have hy : Nat.nth Nat.Prime k % 200 < 200 := Nat.mod_lt _ (by norm_num)
    exact digits_step_table _ ih ⟨_, hy⟩ (by show Nat.nth Nat.Prime k % 200 % 2 = 1; omega)
      (by show Nat.nth Nat.Prime k % 200 % 5 ≠ 0; omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;>
      simp [campbell, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three]
  · have hQ := digits_inv n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    obtain ⟨m, hm⟩ : ∃ m, (Finset.range n).prod (Nat.nth Nat.Prime) = 10 * m :=
      ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))).symm⟩
    rw [hm] at hQ
    have hr : m % 20 = 1 ∨ m % 20 = 3 ∨ m % 20 = 7 ∨ m % 20 = 9 ∨ m % 20 = 11 ∨
        m % 20 = 13 ∨ m % 20 = 17 ∨ m % 20 = 19 := by omega
    have hsq : m ^ 2 % 20 = 1 ∨ m ^ 2 % 20 = 9 := by
      rw [Nat.pow_mod]
      rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
    have hc : campbell n = 100 * m ^ 2 + 1 := by
      simp only [campbell, hm]
      ring
    rw [hc]
    generalize m ^ 2 = k at hsq ⊢
    omega
