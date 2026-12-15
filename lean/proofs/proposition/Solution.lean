import Target

theorem e8cfa_iter (k : ℕ) (σ : Equiv.Perm (ZMod k × ZMod k))
    (hσ : ∀ p : ZMod k × ZMod k, σ p = (p.2, p.1 + p.2)) (m : ℕ) :
    (σ ^ m) ((0 : ZMod k), (1 : ZMod k)) = ((Nat.fib m : ZMod k), (Nat.fib (m + 1) : ZMod k)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ]
    simp [Nat.fib_add_two]

theorem e8cfa_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℕ, 1 ≤ d ∧ (Nat.fib d : ZMod k) = 0 ∧ (Nat.fib (d + 1) : ZMod k) = 1 := by
  have : NeZero k := ⟨by omega⟩
  let σ : Equiv.Perm (ZMod k × ZMod k) :=
    { toFun := fun p => (p.2, p.1 + p.2)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hσ : ∀ p : ZMod k × ZMod k, σ p = (p.2, p.1 + p.2) := fun p => rfl
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have h := e8cfa_iter k σ hσ (orderOf σ)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
  exact ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2.symm⟩

theorem e8cfa_returns_iff (k d : ℕ) :
    returnsPair k d ↔ 1 ≤ d ∧ (Nat.fib d : ZMod k) = 0 ∧ (Nat.fib (d + 1) : ZMod k) = 1 := by
  unfold returnsPair
  rw [ZMod.natCast_eq_zero_iff, ← Nat.cast_one (R := ZMod k), ZMod.natCast_eq_natCast_iff',
    Nat.dvd_iff_mod_eq_zero]

theorem e8cfa_period (k d : ℕ) (h0 : (Nat.fib d : ZMod k) = 0) (h1 : (Nat.fib (d + 1) : ZMod k) = 1)
    (j : ℕ) : (Nat.fib (j + d) : ZMod k) = Nat.fib j := by
  cases j with
  | zero => simpa using h0
  | succ n =>
    have e : n + 1 + d = d + n + 1 := by omega
    rw [e, Nat.fib_add]
    push_cast
    rw [h0, h1]
    ring

theorem e8cfa_block_shift (k d : ℕ) (h0 : (Nat.fib d : ZMod k) = 0)
    (h1 : (Nat.fib (d + 1) : ZMod k) = 1) (i q : ℕ) :
    (fibBlock (i + d * q) k : ZMod k) = fibBlock i k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← ih]
    unfold fibBlock
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : i + d * (q + 1) + j = (i + d * q + j) + d := by ring
    rw [e, e8cfa_period k d h0 h1]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k hk
  have hex : ∃ r, returnsPair k r := by
    obtain ⟨d, hd⟩ := e8cfa_exists k hk
    exact ⟨d, (e8cfa_returns_iff k d).mpr hd⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun r hr => Nat.find_min' hex hr⟩, ?_, ?_⟩
  · have hs := (e8cfa_returns_iff k _).mp (Nat.find_spec hex)
    intro j
    rw [← ZMod.natCast_eq_natCast_iff']
    exact e8cfa_period k _ hs.2.1 hs.2.2 j
  · have hs := (e8cfa_returns_iff k _).mp (Nat.find_spec hex)
    set d := Nat.find hex with hd
    have hdpos : 0 < d := hs.1
    constructor
    · rintro ⟨-, i, hi, hdiv⟩
      refine ⟨(i - 1) % d + 1, by omega, ?_, ?_⟩
      · have := Nat.mod_lt (i - 1) hdpos
        omega
      · have hsplit : i = ((i - 1) % d + 1) + d * ((i - 1) / d) := by
          have := Nat.mod_add_div (i - 1) d
          omega
        rw [← ZMod.natCast_eq_zero_iff, ← e8cfa_block_shift k d hs.2.1 hs.2.2 _ ((i - 1) / d),
          ← hsplit, ZMod.natCast_eq_zero_iff]
        exact hdiv
    · rintro ⟨i, hi, -, hdiv⟩
      exact ⟨hk, i, hi, hdiv⟩
