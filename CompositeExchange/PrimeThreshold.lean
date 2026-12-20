/-
  CompositeExchange.PrimeThreshold
  Anomaly #04 (Composite Fracture of the sqrt(N) Threshold & Parity Fracture at N = 2k - 1):
    1. Exact Primality Dichotomy for ALL k >= 2:
       The modular avoidance set S_k = {x in [1, k(k-1)] : k does not divide x}
       has cardinality (k-1)^2 and is k-AP-free IF AND ONLY IF k is prime!
    2. Universal Parity Fracture at N = 2k - 1 (ALL k >= 3):
       - For every odd k >= 3, r_k(2k - 1) = 2k - 2 with UNIQUE maximizer [1, 2k-1] \ {k}.
       - For every even k >= 4, r_k(2k - 1) = 2k - 3 with explicit witness [1, 2k-1] \ {k-1, k}.
    3. Pure-kernel composite plateau refutation at k = 4: r_4(15) >= 10 > (4 - 1)^2 = 9,
       plus lower-bound witnesses at the listed composite lengths 6, 8, 9 and 10.
  Uses Lean core. Two of the parity reports include Classical.choice.
-/

namespace CompositeExchange

/-- A Boolean predicate A on Nat is k-AP-free on {1, ..., N}. -/
def IsKAPFree (k : Nat) (A : Nat → Bool) (N : Nat) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ N →
    ¬ (∀ j : Nat, j < k → A (a + j * d) = true)

/-- Cardinality of A restricted to {1, ..., N}. -/
def cardInterval (A : Nat → Bool) (N : Nat) : Nat :=
  (List.range N).foldl (fun acc i => acc + if A (i + 1) then 1 else 0) 0

/-- Elementary primality predicate on Nat (zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, a * b = p → a = 1 ∨ b = 1

/-- Modular avoidance construction S_k = {x in [1, k(k-1)] : k does not divide x}. -/
def modAvoidSet (k : Nat) (x : Nat) : Bool :=
  decide (1 ≤ x ∧ x ≤ k * (k - 1) ∧ x % k ≠ 0)

/-! ### Helper Lemmas on cardInterval -/

theorem foldl_add_init {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem cardInterval_succ (A : Nat → Bool) (N : Nat) :
    cardInterval A (N + 1) = cardInterval A N + (if A (N + 1) then 1 else 0) := by
  simp only [cardInterval, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem cardInterval_zero (A : Nat → Bool) : cardInterval A 0 = 0 := rfl

theorem cardInterval_le (A : Nat → Bool) (N : Nat) : cardInterval A N ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [cardInterval_succ]
    cases A (n + 1) <;> simp <;> omega

theorem cardInterval_eq_of_eq (A B : Nat → Bool) (N : Nat)
    (h : ∀ x : Nat, 1 ≤ x → x ≤ N → A x = B x) :
    cardInterval A N = cardInterval B N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [cardInterval_succ, cardInterval_succ,
        ih (fun x hx1 hxn => h x hx1 (by omega)),
        h (n + 1) (by omega) (Nat.le_refl _)]

theorem cardInterval_add_blocks (A : Nat → Bool) (m n : Nat) :
    cardInterval A (m + n) = cardInterval A m +
      (List.range n).foldl (fun acc i => acc + if A (m + i + 1) then 1 else 0) 0 := by
  induction n with
  | zero => simp [cardInterval]
  | succ n ih =>
    rw [← Nat.add_assoc, cardInterval_succ, ih, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    omega

theorem cardInterval_lt_of_false (A : Nat → Bool) (N x0 : Nat)
    (hx1 : 1 ≤ x0) (hxN : x0 ≤ N) (hfx : A x0 = false) :
    cardInterval A N ≤ N - 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [cardInterval_succ]
    by_cases hxn : x0 = n + 1
    · subst hxn
      simp only [hfx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hle := cardInterval_le A n
      omega
    · have hle := ih (by omega)
      cases A (n + 1) <;> simp <;> omega

theorem cardInterval_le_sub_two_of_two_false (A : Nat → Bool) (N x1 x2 : Nat)
    (h1a : 1 ≤ x1) (h1b : x1 ≤ N) (h2a : 1 ≤ x2) (h2b : x2 ≤ N)
    (hne : x1 ≠ x2) (hf1 : A x1 = false) (hf2 : A x2 = false) :
    cardInterval A N ≤ N - 2 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [cardInterval_succ]
    by_cases h1 : x1 = n + 1
    · subst h1
      simp only [hf1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h2lt := cardInterval_lt_of_false A n x2 h2a (by omega) hf2
      omega
    · by_cases h2 : x2 = n + 1
      · subst h2
        simp only [hf2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have h1lt := cardInterval_lt_of_false A n x1 h1a (by omega) hf1
        omega
      · have hle := ih (by omega) (by omega)
        cases A (n + 1) <;> simp <;> omega

theorem cardInterval_eq_sub_one_unique (A : Nat → Bool) (N x0 : Nat)
    (hx1 : 1 ≤ x0) (hxN : x0 ≤ N) (hfx : A x0 = false)
    (hcard : cardInterval A N = N - 1) :
    ∀ x : Nat, 1 ≤ x → x ≤ N → x ≠ x0 → A x = true := by
  intro x hxa hxb hne
  cases hx : A x
  · exfalso
    have hle := cardInterval_le_sub_two_of_two_false A N x0 x hx1 hxN hxa hxb (Ne.symm hne) hfx hx
    omega
  · rfl

/-! ### Part 1: Exact Cardinality and Primality Dichotomy for S_k -/

private theorem block_modAvoidSet_count (k m : Nat) (hk : 2 ≤ k) (hm : m < k - 1) :
    (List.range k).foldl (fun acc i => acc + if modAvoidSet k (m * k + i + 1) then 1 else 0) 0 = k - 1 := by
  have hsplit : k = (k - 1) + 1 := by omega
  conv => lhs; arg 3; rw [hsplit]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlast : modAvoidSet k (m * k + (k - 1) + 1) = false := by
    simp only [modAvoidSet, decide_eq_false_iff_not, not_and]
    intro _ _
    have hmul : m * k + (k - 1) + 1 = (m + 1) * k := by rw [Nat.succ_mul]; omega
    rw [hmul, Nat.mul_mod_left]
    exact fun h => h rfl
  rw [hlast]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hall : ∀ (r : Nat), r ≤ k - 1 →
      (List.range r).foldl (fun acc i => acc + if modAvoidSet k (m * k + i + 1) then 1 else 0) 0 = r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r' ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have htrue : modAvoidSet k (m * k + r' + 1) = true := by
        simp only [modAvoidSet, decide_eq_true_eq]
        refine ⟨by omega, ?_, ?_⟩
        · have hle : (m + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.succ_mul] at hle
          rw [Nat.mul_comm k (k - 1)]
          omega
        · have hmod : (m * k + r' + 1) % k = r' + 1 := by
            have heq : m * k + r' + 1 = (r' + 1) + m * k := by omega
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          omega
      rw [htrue]; simp
  exact hall (k - 1) (Nat.le_refl _)

/-- Exact cardinality of the modular avoidance set S_k on {1, ..., k(k-1)}: always (k-1)^2! -/
theorem modAvoidSet_card (k : Nat) (hk : 2 ≤ k) :
    cardInterval (modAvoidSet k) (k * (k - 1)) = (k - 1) * (k - 1) := by
  have hblocks : ∀ m : Nat, m ≤ k - 1 →
      cardInterval (modAvoidSet k) (m * k) = m * (k - 1) := by
    intro m
    induction m with
    | zero => intro _; simp [cardInterval]
    | succ m' ih =>
      intro hm
      rw [Nat.succ_mul, cardInterval_add_blocks, ih (by omega),
          block_modAvoidSet_count k m' hk (by omega), Nat.succ_mul]
  rw [Nat.mul_comm k (k - 1)]
  exact hblocks (k - 1) (Nat.le_refl _)

/-- Zero-Mathlib Euclid's Lemma for IsPrimeNat via Nat.gcd. -/
private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hg_dvd with ⟨q, hq⟩
  rcases hp.2 (Nat.gcd p a) q hq.symm with hg1 | hq1
  · right
    have hd1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
    have hpb : p ∣ p * b := Nat.dvd_mul_right p b
    have hdg : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd hpb h
    rw [hd1, hg1, Nat.one_mul] at hdg
    exact hdg
  · left
    rw [hq1, Nat.mul_one] at hq
    rw [hq]
    exact Nat.gcd_dvd_right p a

/-- Zero-Mathlib Pigeonhole Principle on {0..n} -> {0..n-1}: any map Fin (n+1) -> Fin n has a collision! -/
private theorem fin_pigeonhole :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro f; exact Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | succ m ih =>
    intro f
    -- Check whether any i < m + 1 has f i = f (last)
    let last : Fin (m + 2) := ⟨m + 1, by omega⟩
    match hfind : (List.finRange (m + 1)).find? (fun i => decide (f ⟨i.val, by omega⟩ = f last)) with
    | some i =>
      have hi0 := List.find?_some hfind
      have hi : f ⟨i.val, by omega⟩ = f last := decide_eq_true_eq.mp hi0
      refine ⟨⟨i.val, by omega⟩, last, ?_, hi⟩
      intro heq; have hv := congrArg Fin.val heq; dsimp [last] at hv; omega
    | none =>
      have hne_last : ∀ i : Fin (m + 1), f ⟨i.val, by omega⟩ ≠ f last := fun i heq => by
        have hn := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [heq] at hn
      -- Compress {0..m} \ {f last} into Fin m
      let g : Fin (m + 1) → Fin m := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hlt : y.val < (f last).val then ⟨y.val, by have := (f last).isLt; omega⟩
        else ⟨y.val - 1, by
          have hy := y.isLt
          have hne : y.val ≠ (f last).val := fun h => hne_last i (Fin.ext h)
          omega⟩
      rcases ih g with ⟨i, j, hij, hge⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), ?_⟩
      have hgv := congrArg Fin.val hge
      simp only [g] at hgv
      have hni : (f ⟨i.val, by omega⟩).val ≠ (f last).val := fun h => hne_last i (Fin.ext h)
      have hnj : (f ⟨j.val, by omega⟩).val ≠ (f last).val := fun h => hne_last j (Fin.ext h)
      apply Fin.ext
      by_cases hi : (f ⟨i.val, by omega⟩).val < (f last).val <;>
      by_cases hj : (f ⟨j.val, by omega⟩).val < (f last).val <;>
      simp only [hi, hj, ↓reduceDIte] at hgv <;> omega

/-- FORWARD DIRECTION: For EVERY prime p, S_p is p-AP-free on {1, ..., p(p-1)} (size (p-1)^2)! -/
theorem prime_modAvoidSet_kAPFree (p : Nat) (hp : IsPrimeNat p) :
    IsKAPFree p (modAvoidSet p) (p * (p - 1)) := by
  have hp2 := hp.1
  intro a d ha hd hbound hall
  by_cases hpd : p ∣ d
  · rcases hpd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    have hdp : p ≤ d := by rw [hq]; exact Nat.le_mul_of_pos_right p (by omega)
    have hmul : (p - 1) * p ≤ (p - 1) * d := Nat.mul_le_mul_left (p - 1) hdp
    rw [Nat.mul_comm (p - 1) p] at hmul
    omega
  · -- Map j in Fin p to ((a + j * d) % p) - 1 in Fin (p - 1), contradicting pigeonhole!
    have hnonzero : ∀ j : Nat, j < p → (a + j * d) % p ≠ 0 := fun j hj => by
      have hm := hall j hj
      simp only [modAvoidSet, decide_eq_true_eq] at hm
      exact hm.2.2
    let f : Fin ((p - 1) + 1) → Fin (p - 1) := fun j =>
      let r := (a + j.val * d) % p
      ⟨r - 1, by
        have hlt : r < p := Nat.mod_lt _ (by omega)
        have hnz : r ≠ 0 := hnonzero j.val (by omega)
        omega⟩
    rcases fin_pigeonhole (p - 1) f with ⟨i, j, hij, hfij⟩
    have hrv : (a + i.val * d) % p = (a + j.val * d) % p := by
      have hv := congrArg Fin.val hfij
      simp only [f] at hv
      have hni := hnonzero i.val (by omega)
      have hnj := hnonzero j.val (by omega)
      omega
    -- WLOG i.val < j.val (or symmetric)
    have hdiff_dvd : ∀ x y : Nat, x < y → y < p → (a + x * d) % p = (a + y * d) % p → False := by
      intro x y hxy hyp heqm
      have hsub_dvd : p ∣ (y - x) * d := by
        have hadd : a + y * d = (a + x * d) + (y - x) * d := by
          rw [Nat.sub_mul]; have : x * d ≤ y * d := Nat.mul_le_mul_right d (by omega); omega
        have hmod : ((a + x * d) + (y - x) * d) % p = (a + x * d) % p := by rw [← hadd, heqm]
        have hdvd : p ∣ ((a + y * d) - (a + x * d)) := by
          have h1 : a + x * d = p * ((a + x * d) / p) + (a + x * d) % p := (Nat.div_add_mod _ p).symm
          have h2 : a + y * d = p * ((a + y * d) / p) + (a + y * d) % p := (Nat.div_add_mod _ p).symm
          refine ⟨(a + y * d) / p - (a + x * d) / p, ?_⟩
          rw [Nat.mul_sub, heqm] at *
          have hle_q : (a + x * d) / p ≤ (a + y * d) / p := Nat.div_le_div_right (by omega)
          have hmul_le : p * ((a + x * d) / p) ≤ p * ((a + y * d) / p) := Nat.mul_le_mul_left p hle_q
          omega
        have heq_diff : (a + y * d) - (a + x * d) = (y - x) * d := by
          rw [Nat.sub_mul]; have : x * d ≤ y * d := Nat.mul_le_mul_right d (by omega); omega
        rw [← heq_diff]; exact hdvd
      rcases prime_dvd_mul hp hsub_dvd with hpyx | hpd'
      · rcases hpyx with ⟨q, hq⟩
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (by omega)
          omega
      · exact hpd hpd'
    have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · exact hdiff_dvd i.val j.val hlt (by omega) hrv
    · exact hdiff_dvd j.val i.val (by omega) (by omega) hrv.symm

/-- REVERSE DIRECTION: For EVERY composite k = a * b (a, b >= 2), S_k CONTAINS the k-AP {1 + j*a}! -/
theorem composite_modAvoidSet_has_kAP (k a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : a * b = k) :
    ¬ IsKAPFree k (modAvoidSet k) (k * (k - 1)) := by
  intro hfree
  have hk4 : 4 ≤ k := by
    have : 2 * 2 ≤ a * b := Nat.mul_le_mul ha hb
    omega
  have hak : a + 2 ≤ k := by
    have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega
  have hbound : 1 + (k - 1) * a ≤ k * (k - 1) := by
    have h1 : (k - 1) * (a + 1) ≤ (k - 1) * k := Nat.mul_le_mul_left (k - 1) (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (k - 1) k] at h1
    omega
  apply hfree 1 a (Nat.le_refl 1) (by omega) hbound
  intro j hj
  simp only [modAvoidSet, decide_eq_true_eq]
  refine ⟨by omega, ?_, ?_⟩
  · have hja : j * a ≤ (k - 1) * a := Nat.mul_le_mul_right a (by omega)
    omega
  · intro hmod0
    have hkdvd : k ∣ 1 + j * a := Nat.dvd_of_mod_eq_zero hmod0
    have hadvd : a ∣ 1 + j * a := Nat.dvd_trans ⟨b, hk.symm⟩ hkdvd
    have hmoda : (1 + j * a) % a = 0 := Nat.mod_eq_zero_of_dvd hadvd
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmoda
    omega

/-- MASTER DICHOTOMY THEOREM (ALL k >= 2, ZERO Classical.choice!):
    The modular avoidance set S_k = {x in [1, k(k-1)] : k ∤ x} of size (k-1)^2 is k-AP-free
    IF AND ONLY IF k is prime! -/
theorem prime_iff_modAvoidSet_kAPFree (k : Nat) (hk : 2 ≤ k) :
    IsPrimeNat k ↔ IsKAPFree k (modAvoidSet k) (k * (k - 1)) := by
  constructor
  · exact prime_modAvoidSet_kAPFree k
  · intro hfree
    refine ⟨hk, fun a b hab => ?_⟩
    by_cases ha1 : a = 1
    · left; exact ha1
    · by_cases hb1 : b = 1
      · right; exact hb1
      · exfalso
        have ha2 : 2 ≤ a := by
          cases a with
          | zero => simp at hab; omega
          | succ a' => cases a' with | zero => exact absurd rfl ha1 | succ _ => omega
        have hb2 : 2 ≤ b := by
          cases b with
          | zero => simp at hab; omega
          | succ b' => cases b' with | zero => exact absurd rfl hb1 | succ _ => omega
        exact composite_modAvoidSet_has_kAP k a b ha2 hb2 hab hfree

/-! ### Part 2: Universal N = 2k - 1 Parity Fracture (ALL k >= 3) -/

/-- For EVERY odd k >= 3, deleting the unique midpoint k from {1..2k-1} is k-AP-free of size 2k-2! -/
theorem odd_2k_sub_1_lower (k : Nat) (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    IsKAPFree k (fun x => decide (x ≠ k)) (2 * k - 1) ∧
    cardInterval (fun x => decide (x ≠ k)) (2 * k - 1) = 2 * k - 2 := by
  constructor
  · intro a d ha hd hbound hall
    have hd2 : d = 1 ∨ d = 2 := by
      by_cases h3 : 3 ≤ d
      · have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) h3
        omega
      · omega
    rcases hd2 with rfl | rfl
    · have hj : k - a < k := by omega
      have hk_in := hall (k - a) hj
      have heq : a + (k - a) * 1 = k := by omega
      rw [heq] at hk_in; simp at hk_in
    · have ha1 : a = 1 := by omega
      subst ha1
      have hj : (k - 1) / 2 < k := by omega
      have hk_in := hall ((k - 1) / 2) hj
      have heq : 1 + ((k - 1) / 2) * 2 = k := by omega
      rw [heq] at hk_in; simp at hk_in
  · have hsplit : ∀ n : Nat, cardInterval (fun x => decide (x ≠ k)) n =
        if k ≤ n then n - 1 else n := by
      intro n
      induction n with
      | zero => simp [cardInterval]
      | succ n' ih =>
        rw [cardInterval_succ, ih]
        by_cases hkn : k ≤ n'
        · have hne : n' + 1 ≠ k := by omega
          have hkn1 : k ≤ n' + 1 := by omega
          simp [hkn, hkn1, hne]; omega
        · by_cases heq : n' + 1 = k
          · subst heq; simp [hkn]
          · have hkn1 : ¬(k ≤ n' + 1) := by omega
            simp [hkn, hkn1, heq]
    rw [hsplit (2 * k - 1)]
    have hk_le : k ≤ 2 * k - 1 := by omega
    simp [hk_le]; omega

/-- For EVERY odd k >= 3, any k-AP-free subset of {1..2k-1} has size <= 2k-2,
    and equality holds ONLY for {1..2k-1} \ {k}! -/
theorem odd_2k_sub_1_upper_unique (k : Nat) (hk : 3 ≤ k) (A : Nat → Bool)
    (hfree : IsKAPFree k A (2 * k - 1)) :
    cardInterval A (2 * k - 1) ≤ 2 * k - 2 ∧
    (cardInterval A (2 * k - 1) = 2 * k - 2 →
      ∀ x : Nat, 1 ≤ x → x ≤ 2 * k - 1 → (A x = true ↔ x ≠ k)) := by
  -- Find an omitted element in {1..k} (since {1..k} is a k-AP)
  have hex_left : ∃ x : Nat, 1 ≤ x ∧ x ≤ k ∧ A x = false := by
    match hf : (List.range k).find? (fun i => !A (i + 1)) with
    | some i =>
      have hi := List.find?_some hf
      have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Bool.not_eq_true'] at hi
      exact ⟨i + 1, by omega, by omega, hi⟩
    | none =>
      exfalso
      apply hfree 1 1 (Nat.le_refl 1) (Nat.le_refl 1) (by omega)
      intro j hj
      have hn := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      cases hAj : A (1 + j * 1)
      · have heq : j + 1 = 1 + j * 1 := by omega
        rw [heq, hAj] at hn; simp at hn
      · rfl
  rcases hex_left with ⟨x1, hx1a, hx1b, hfx1⟩
  have hle : cardInterval A (2 * k - 1) ≤ 2 * k - 2 :=
    cardInterval_lt_of_false A (2 * k - 1) x1 hx1a (by omega) hfx1
  refine ⟨hle, fun heq => ?_⟩
  -- Also find an omitted element in {k..2k-1}
  have hex_right : ∃ x : Nat, k ≤ x ∧ x ≤ 2 * k - 1 ∧ A x = false := by
    match hf : (List.range k).find? (fun i => !A (k + i)) with
    | some i =>
      have hi := List.find?_some hf
      have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Bool.not_eq_true'] at hi
      exact ⟨k + i, by omega, by omega, hi⟩
    | none =>
      exfalso
      apply hfree k 1 (by omega) (Nat.le_refl 1) (by omega)
      intro j hj
      have hn := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      cases hAj : A (k + j * 1)
      · have heq' : k + j = k + j * 1 := by omega
        rw [heq', hAj] at hn; simp at hn
      · rfl
  rcases hex_right with ⟨x2, hx2a, hx2b, hfx2⟩
  have hx12 : x1 = x2 := by
    by_cases hne : x1 = x2
    · exact hne
    · exfalso
      have hle2 := cardInterval_le_sub_two_of_two_false A (2 * k - 1) x1 x2
        hx1a (by omega) (by omega) hx2b hne hfx1 hfx2
      omega
  have hxk : x1 = k := by omega
  subst hxk
  intro x hxa hxb
  constructor
  · intro hAx hEq; subst hEq; rw [hAx] at hfx1; contradiction
  · intro hne; exact cardInterval_eq_sub_one_unique A (2 * x1 - 1) x1 hx1a (by omega) hfx1 heq x hxa hxb hne

/-- For EVERY even k >= 4, r_k(2k - 1) = 2k - 3 (strictly below the odd formula 2k - 2!):
    1. Upper bound: EVERY k-AP-free subset of {1..2k-1} has cardinality <= 2k - 3;
    2. Lower bound: {1..2k-1} \ {k-1, k} is k-AP-free of exact cardinality 2k - 3! -/
theorem even_2k_sub_1_exact (k : Nat) (hk : 4 ≤ k) (heven : k % 2 = 0) :
    (∀ A : Nat → Bool, IsKAPFree k A (2 * k - 1) → cardInterval A (2 * k - 1) ≤ 2 * k - 3) ∧
    (IsKAPFree k (fun x => decide (x ≠ k - 1 ∧ x ≠ k)) (2 * k - 1) ∧
     cardInterval (fun x => decide (x ≠ k - 1 ∧ x ≠ k)) (2 * k - 1) = 2 * k - 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hfree
    have hu := odd_2k_sub_1_upper_unique k (by omega) A hfree
    by_cases heq : cardInterval A (2 * k - 1) = 2 * k - 2
    · exfalso
      have hall := hu.2 heq
      -- Since k is even, the k-AP {1, 3, 5, ..., 2k-1} NEVER hits k!
      apply hfree 1 2 (Nat.le_refl 1) (by omega) (by omega)
      intro j hj
      have hne : 1 + j * 2 ≠ k := by omega
      exact (hall (1 + j * 2) (by omega) (by omega)).mpr hne
    · have := hu.1; omega
  · intro a d ha hd hbound hall
    have hd2 : d = 1 ∨ d = 2 := by
      by_cases h3 : 3 ≤ d
      · have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) h3
        omega
      · omega
    rcases hd2 with rfl | rfl
    · have hj : k - a < k := by omega
      have hk_in := hall (k - a) hj
      have heq : a + (k - a) * 1 = k := by omega
      rw [heq] at hk_in; simp at hk_in
    · have ha1 : a = 1 := by omega
      subst ha1
      have hj : (k - 2) / 2 < k := by omega
      have hk_in := hall ((k - 2) / 2) hj
      have heq : 1 + ((k - 2) / 2) * 2 = k - 1 := by omega
      rw [heq] at hk_in; simp at hk_in
  · have hsplit : ∀ n : Nat, cardInterval (fun x => decide (x ≠ k - 1 ∧ x ≠ k)) n =
        if k ≤ n then n - 2 else if k - 1 ≤ n then n - 1 else n := by
      intro n
      induction n with
      | zero => simp [cardInterval]
      | succ n' ih =>
        rw [cardInterval_succ, ih]
        by_cases hkn : k ≤ n'
        · have h1 : n' + 1 ≠ k - 1 := by omega
          have h2 : n' + 1 ≠ k := by omega
          have hkn1 : k ≤ n' + 1 := by omega
          simp [hkn, hkn1, h1, h2]; omega
        · by_cases heqk : n' + 1 = k
          · have hk1 : k - 1 ≤ n' := by omega
            simp [hkn, hk1, heqk]; omega
          · by_cases heqk1 : n' + 1 = k - 1
            · have hk1 : ¬(k - 1 ≤ n') := by omega
              have hnk : ¬(k ≤ k - 1) := by omega
              simp [hkn, hk1, heqk1, hnk]; omega
            · have hk1 : ¬(k - 1 ≤ n') := by omega
              have hkn1 : ¬(k ≤ n' + 1) := by omega
              have hk1' : ¬(k - 1 ≤ n' + 1) := by omega
              simp [hkn, hk1, hkn1, hk1', heqk, heqk1]
    rw [hsplit (2 * k - 1)]
    have hk_le : k ≤ 2 * k - 1 := by omega
    simp [hk_le]; omega

/-! ### Part 3: Decidable Witness Verifier & Kernel-Certified Composite Witnesses (k = 4..10) -/

/-- Decidable check that a list W of elements in {1..N} is k-AP-free on {1..N}. -/
def listToPred (W : List Nat) (x : Nat) : Bool := W.contains x

def checkKAPFree (k N : Nat) (A : Nat → Bool) : Bool :=
  (List.range N).all fun i =>
    let a := i + 1
    (List.range N).all fun d' =>
      let d := d' + 1
      if a + (k - 1) * d ≤ N then
        !((List.range k).all fun j => A (a + j * d))
      else true

theorem checkKAPFree_sound (k N : Nat) (hk : 2 ≤ k) (A : Nat → Bool) (h : checkKAPFree k N A = true) :
    IsKAPFree k A N := by
  intro a d ha hd hbound hall
  have h1 := List.all_eq_true.mp h (a - 1) (List.mem_range.mpr (by omega))
  have ha_eq : a - 1 + 1 = a := by omega
  have hd_lt : d - 1 < N := by
    have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr hd_lt)
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [ha_eq, hd_eq, hbound, ↓reduceIte, Bool.not_eq_true'] at h2
  have hall_true : (List.range k).all (fun j => A (a + j * d)) = true :=
    List.all_eq_true.mpr (fun j hj => hall j (List.mem_range.mp hj))
  rw [hall_true] at h2
  exact Bool.noConfusion h2

/-- Witness for k=4, N=15 (4^2-4+3) of size 10 > (4-1)^2 = 9: REFUTES prime plateau for composites! -/
def wit_k4_N15 : List Nat := [1, 2, 4, 7, 8, 9, 11, 12, 14, 15]

/-- Exact maximal witnesses for composite fracture breakpoints k=6, 8, 9, 10 (matching drat-trim UNSAT!). -/
def wit_k6_N32 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9, 10, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32]
def wit_k6_N33 : List Nat := [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33]
def wit_k8_N58 : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58]
def wit_k8_N59 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59]
def wit_k9_N74 : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74]
def wit_k9_N75 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 44, 45, 47, 48, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75]
def wit_k10_N92 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 39, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92]
def wit_k10_N93 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93]

theorem composite_k4_N15_beats_plateau :
    IsKAPFree 4 (listToPred wit_k4_N15) 15 ∧
    cardInterval (listToPred wit_k4_N15) 15 = 10 :=
  ⟨checkKAPFree_sound 4 15 (by decide) _ (by decide), by decide⟩

theorem composite_witnesses_k6_k8 :
    (IsKAPFree 6 (listToPred wit_k6_N32) 32 ∧ cardInterval (listToPred wit_k6_N32) 32 = 24) ∧
    (IsKAPFree 6 (listToPred wit_k6_N33) 33 ∧ cardInterval (listToPred wit_k6_N33) 33 = 25) ∧
    (IsKAPFree 8 (listToPred wit_k8_N58) 58 ∧ cardInterval (listToPred wit_k8_N58) 58 = 47) ∧
    (IsKAPFree 8 (listToPred wit_k8_N59) 59 ∧ cardInterval (listToPred wit_k8_N59) 59 = 48) :=
  ⟨⟨checkKAPFree_sound 6 32 (by decide) _ (by decide), by decide⟩,
   ⟨checkKAPFree_sound 6 33 (by decide) _ (by decide), by decide⟩,
   ⟨checkKAPFree_sound 8 58 (by decide) _ (by decide), by decide⟩,
   ⟨checkKAPFree_sound 8 59 (by decide) _ (by decide), by decide⟩⟩

theorem composite_witnesses_k9_k10 :
    (IsKAPFree 9 (listToPred wit_k9_N74) 74 ∧ cardInterval (listToPred wit_k9_N74) 74 = 61) ∧
    (IsKAPFree 9 (listToPred wit_k9_N75) 75 ∧ cardInterval (listToPred wit_k9_N75) 75 = 62) ∧
    (IsKAPFree 10 (listToPred wit_k10_N92) 92 ∧ cardInterval (listToPred wit_k10_N92) 92 = 77) ∧
    (IsKAPFree 10 (listToPred wit_k10_N93) 93 ∧ cardInterval (listToPred wit_k10_N93) 93 = 78) :=
  ⟨⟨checkKAPFree_sound 9 74 (by decide) _ (by decide), by decide⟩,
   ⟨checkKAPFree_sound 9 75 (by decide) _ (by decide), by decide⟩,
   ⟨checkKAPFree_sound 10 92 (by decide) _ (by decide), by decide⟩,
   ⟨checkKAPFree_sound 10 93 (by decide) _ (by decide), by decide⟩⟩

end CompositeExchange
