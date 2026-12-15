/-
  Palomar Benchmark Verified Solution: Pillar 6 (CompositeExchange)
-/
import CompositeExchange

namespace CompositeExchangeSolution

theorem challenge_prime_iff_modAvoidSet_kAPFree (k : Nat) (hk : 2 ≤ k) :
    CompositeExchange.IsPrimeNat k ↔
    CompositeExchange.IsKAPFree k (CompositeExchange.modAvoidSet k) (k * (k - 1)) :=
  CompositeExchange.prime_iff_modAvoidSet_kAPFree k hk

theorem challenge_even_2k_sub_1_exact (k : Nat) (hk : 4 ≤ k) (heven : k % 2 = 0) :
    (∀ A : Nat → Bool, CompositeExchange.IsKAPFree k A (2 * k - 1) →
     CompositeExchange.cardInterval A (2 * k - 1) ≤ 2 * k - 3) ∧
    (CompositeExchange.IsKAPFree k (fun x => decide (x ≠ k - 1 ∧ x ≠ k)) (2 * k - 1) ∧
     CompositeExchange.cardInterval (fun x => decide (x ≠ k - 1 ∧ x ≠ k)) (2 * k - 1) = 2 * k - 3) :=
  CompositeExchange.even_2k_sub_1_exact k hk heven

theorem challenge_record_n12_stats :
    CompositeExchange.count3APs CompositeExchange.L12 = 23 ∧
    CompositeExchange.count3APs CompositeExchange.R12 = 22 ∧
    CompositeExchange.stats3AP CompositeExchange.L12 = (935, 7, 9) ∧
    CompositeExchange.stats3AP CompositeExchange.R12 = (867, 7, 2) := by
  have h := CompositeExchange.stats_record_n12
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem challenge_stride29_3APFree_iff_slices (A B S : Nat → Prop)
    (hA : CompositeExchange.Is3APFreeSet A)
    (hB : ∀ b : Nat, B b → 1 ≤ b ∧ b ≤ 15)
    (hsub : ∀ x : Nat, S x → CompositeExchange.BlockUnion 29 A B x) :
    CompositeExchange.Is3APFreeSet S ↔
    ∀ a : Nat, A a → CompositeExchange.Is3APFreeSet (fun b => B b ∧ S (29 * a + b)) :=
  CompositeExchange.stride29_3APFree_iff_slices A B S hA hB hsub

end CompositeExchangeSolution
