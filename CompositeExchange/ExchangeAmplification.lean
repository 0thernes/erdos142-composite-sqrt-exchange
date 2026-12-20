/-
  CompositeExchange.ExchangeAmplification

  Exact evaluations on six specified lists, separation at stride 29 and
  numerical inequalities for natural exponents. The combinatorial product
  identities are derived in the paper by the independent choice of slices.
  Historical declaration names carry no claim of optimality or priority.
-/

namespace CompositeExchange

/-- Number of nontrivial 3-APs {x < y < z} (x + z = 2*y) inside a strictly increasing list L. -/
def count3APs (L : List Nat) : Nat :=
  let rec go1 : List Nat → Nat
    | [] => 0
    | x :: xs =>
      let rec go2 : List Nat → Nat
        | [] => 0
        | y :: ys =>
          let hits := ys.foldl (fun acc z => if x + z == 2 * y then acc + 1 else acc) 0
          hits + go2 ys
      go2 xs + go1 xs
  go1 L

/-- Check whether a subset avoids all 3-APs. -/
def isSub3APFree (_L : List Nat) (chosen : List Nat) : Bool :=
  count3APs chosen == 0

/-- Exact (I_3, r_3, maxCount) computed by structural recursion over elements of L.
    Uses a reverse-built prefix `chosen` and checks only new 3-APs ending at the newly added element z
    (since L is strictly increasing, every 3-AP has a unique largest element z!). -/
def has3APEndingAt (chosen : List Nat) (z : Nat) : Bool :=
  chosen.any fun y =>
    2 * y ≥ z && chosen.contains (2 * y - z) && (2 * y - z < y)

def mergeStats (s1 s2 : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (i1, r1, m1) := s1
  let (i2, r2, m2) := s2
  let r := if r1 ≥ r2 then r1 else r2
  let m := if r1 > r2 then m1 else if r2 > r1 then m2 else m1 + m2
  (i1 + i2, r, m)

/-- Structural recursion computing exact (I_3, r_3, maxCount) of a strictly increasing list L! -/
def stats3APGo (chosen : List Nat) (sz : Nat) : List Nat → Nat × Nat × Nat
  | [] => (1, sz, 1)
  | z :: rest =>
    let skip := stats3APGo chosen sz rest
    if has3APEndingAt chosen z then skip
    else mergeStats skip (stats3APGo (z :: chosen) (sz + 1) rest)

def stats3AP (L : List Nat) : Nat × Nat × Nat :=
  stats3APGo [] 0 L

/-- Regression at the lower endpoint. The old strict test omitted 0 + 2 = 2*1. -/
theorem zero_endpoint_counts :
    count3APs [0, 1, 2] = 1 ∧ stats3AP [0, 1, 2] = (7, 2, 3) ∧
    stats3AP [0, 1, 3] = (8, 3, 1) := by
  decide

/-- The excess ratio is (68/867)/(1/124). These integer tests bracket it. -/
theorem excess_ratio_comparison :
    972 * 867 < 100 * 68 * 124 ∧ 100 * 68 * 124 < 973 * 867 := by
  decide

/-- Baseline n = 8 anti-monotone single-element swap pair (9 <-> 10: 125 vs 124, 7 vs 4 maximizers). -/
def L8 : List Nat := [1, 2, 3, 4, 6, 7, 8, 10]
def R8 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9]

/-- n = 9 single-element swap pair (5 <-> 6): 227 vs 213 (+6.57%, 8.1x baseline!). -/
def L9 : List Nat := [1, 2, 3, 4, 5, 7, 9, 11, 12]
def R9 : List Nat := [1, 2, 3, 4, 6, 7, 9, 11, 12]

/-- n = 12 pair: 935 vs 867 (+7.84%, 9.7x baseline; 9 vs 2 maximizers = 4.5x collapse!). -/
def L12 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15]
def R12 : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15]

/-- Kernel-verified exact statistics of the n = 8 baseline pair. -/
theorem stats_baseline_n8 :
    L8.length = 8 ∧ R8.length = 8 ∧
    count3APs L8 = 9 ∧ count3APs R8 = 8 ∧
    stats3AP L8 = (125, 5, 7) ∧ stats3AP R8 = (124, 5, 4) := by
  decide

/-- Kernel-verified exact statistics of the n = 9 single-element swap pair (227 vs 213). -/
theorem stats_record_swap_n9 :
    L9.length = 9 ∧ R9.length = 9 ∧
    count3APs L9 = 11 ∧ count3APs R9 = 10 ∧
    stats3AP L9 = (227, 6, 5) ∧ stats3AP R9 = (213, 6, 2) := by
  decide

/-- Kernel-verified exact statistics of the n = 12 pair (935 vs 867, 9 vs 2 maximizers). -/
theorem stats_record_n12 :
    L12.length = 12 ∧ R12.length = 12 ∧
    count3APs L12 = 23 ∧ count3APs R12 = 22 ∧
    stats3AP L12 = (935, 7, 9) ∧ stats3AP R12 = (867, 7, 2) := by
  decide

/-- Exact integer amplification comparisons (9.7x over 125/124, and 9/2 > 7/4 for maximizer collapse!). -/
theorem record_beats_baseline :
    -- (227/213 - 1) > 8 * (125/124 - 1)  <=>  14 * 124 > 8 * 213
    14 * 124 > 8 * 213 ∧
    -- (935/867 - 1) > 9 * (125/124 - 1)  <=>  68 * 124 > 9 * 867
    68 * 124 > 9 * 867 ∧
    -- 9/2 > 2 * (7/4)  <=>  9 * 4 > 2 * 7 * 2
    9 * 4 > 2 * 7 * 2 := by
  decide

/-! ### Universal Stride-29 Zero-Cross-Block Decomposition (ALL d >= 1!) -/

/-- A subset A of Nat is 3-AP-free if no x < y < z in A satisfy x + z = 2*y. -/
def Is3APFreeSet (A : Nat → Prop) : Prop :=
  ∀ a1 a2 a3 : Nat, A a1 → A a2 → A a3 → a1 < a2 → a2 < a3 → a1 + a3 ≠ 2 * a2

/-- Block union U(A, B) at stride M: {M * a + b | a in A, b in B}. -/
def BlockUnion (M : Nat) (A B : Nat → Prop) (x : Nat) : Prop :=
  ∃ a b : Nat, A a ∧ B b ∧ x = M * a + b

/-- Helper: unique block decomposition when B subset [1, 15] and M = 29. -/
theorem block_coord_unique (a1 b1 a2 b2 : Nat)
    (hb1l : 1 ≤ b1) (hb1u : b1 ≤ 15) (hb2l : 1 ≤ b2) (hb2u : b2 ≤ 15)
    (heq : 29 * a1 + b1 = 29 * a2 + b2) : a1 = a2 ∧ b1 = b2 := by
  constructor <;> omega

/-- MASTER STRIDE-29 ZERO-CROSS-BLOCK THEOREM (ALL 3-AP-free A, ALL B subset [1, 15]!):
    Every nontrivial 3-AP (x < y < z, x + z = 2*y) inside U_29(A, B) lies strictly inside
    a SINGLE block (a1 = a2 = a3), and forms a 3-AP (b1 < b2 < b3, b1 + b3 = 2*b2) inside B! -/
theorem stride29_no_cross_block_3AP (A B : Nat → Prop)
    (hA : Is3APFreeSet A)
    (hB : ∀ b : Nat, B b → 1 ≤ b ∧ b ≤ 15)
    (a1 b1 a2 b2 a3 b3 : Nat)
    (ha1 : A a1) (ha2 : A a2) (ha3 : A a3)
    (hb1 : B b1) (hb2 : B b2) (hb3 : B b3)
    (hlt12 : 29 * a1 + b1 < 29 * a2 + b2)
    (_hlt23 : 29 * a2 + b2 < 29 * a3 + b3)
    (hap : (29 * a1 + b1) + (29 * a3 + b3) = 2 * (29 * a2 + b2)) :
    a1 = a2 ∧ a2 = a3 ∧ b1 < b2 ∧ b2 < b3 ∧ b1 + b3 = 2 * b2 := by
  have ⟨h1l, h1u⟩ := hB b1 hb1
  have ⟨h2l, h2u⟩ := hB b2 hb2
  have ⟨h3l, h3u⟩ := hB b3 hb3
  -- From 29*(a1 + a3) + (b1 + b3) = 29*(2*a2) + 2*b2 and |b1 + b3 - 2*b2| <= 28 < 29,
  -- we MUST have a1 + a3 = 2 * a2!
  have ha_ap : a1 + a3 = 2 * a2 := by omega
  have ha12 : a1 ≤ a2 := by omega
  have ha23 : a2 ≤ a3 := by omega
  have ha_eq : a1 = a2 ∧ a2 = a3 := by
    by_cases h12 : a1 = a2
    · exact ⟨h12, by omega⟩
    · exfalso
      have h12lt : a1 < a2 := by omega
      have h23lt : a2 < a3 := by omega
      exact hA a1 a2 a3 ha1 ha2 ha3 h12lt h23lt ha_ap
  refine ⟨ha_eq.1, ha_eq.2, ?_, ?_, ?_⟩ <;> omega

/-- Equivalence: a subset S of U_29(A, B) is 3-AP-free IF AND ONLY IF every block slice
    S_a = {b in B : 29*a + b in S} is 3-AP-free in B! -/
theorem stride29_3APFree_iff_slices (A B S : Nat → Prop)
    (hA : Is3APFreeSet A)
    (hB : ∀ b : Nat, B b → 1 ≤ b ∧ b ≤ 15)
    (hsub : ∀ x : Nat, S x → BlockUnion 29 A B x) :
    Is3APFreeSet S ↔ ∀ a : Nat, A a → Is3APFreeSet (fun b => B b ∧ S (29 * a + b)) := by
  constructor
  · intro hS a _ b1 b2 b3 ⟨_, hs1⟩ ⟨_, hs2⟩ ⟨_, hs3⟩ h12 h23 hap
    exact hS (29 * a + b1) (29 * a + b2) (29 * a + b3) hs1 hs2 hs3 (by omega) (by omega) (by omega)
  · intro hslices x y z hx hy hz hxy hyz hap
    rcases hsub x hx with ⟨a1, b1, ha1, hb1, rfl⟩
    rcases hsub y hy with ⟨a2, b2, ha2, hb2, rfl⟩
    rcases hsub z hz with ⟨a3, b3, ha3, hb3, rfl⟩
    have ⟨heq12, heq23, hb12, hb23, hbap⟩ :=
      stride29_no_cross_block_3AP A B hA hB a1 b1 a2 b2 a3 b3 ha1 ha2 ha3 hb1 hb2 hb3 hxy hyz hap
    subst heq12; subst heq23
    exact hslices a1 ha1 b1 b2 b3 ⟨hb1, hx⟩ ⟨hb2, hy⟩ ⟨hb3, hz⟩ hb12 hb23 hbap

/-- Numerical comparisons for all positive exponents. The 9.7 factor concerns
the ratio of relative excesses at one block, not logarithmic growth rates. -/
theorem exponential_amplification_all_d (d : Nat) (hd : d ≥ 1) :
    23 * d > 22 * d ∧ 935 ^ d > 867 ^ d ∧ 9 ^ d > 2 ^ d := by
  refine ⟨by omega, ?_, ?_⟩
  · induction d with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k' =>
        have hk := ih (by omega)
        calc 935 ^ (k' + 2) = 935 ^ (k' + 1) * 935 := Nat.pow_succ 935 (k' + 1)
          _ > 867 ^ (k' + 1) * 867 := Nat.mul_lt_mul_of_lt_of_lt hk (by decide)
          _ = 867 ^ (k' + 2) := (Nat.pow_succ 867 (k' + 1)).symm
  · induction d with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k' =>
        have hk := ih (by omega)
        calc 9 ^ (k' + 2) = 9 ^ (k' + 1) * 9 := Nat.pow_succ 9 (k' + 1)
          _ > 2 ^ (k' + 1) * 2 := Nat.mul_lt_mul_of_lt_of_lt hk (by decide)
          _ = 2 ^ (k' + 2) := (Nat.pow_succ 2 (k' + 1)).symm

end CompositeExchange
