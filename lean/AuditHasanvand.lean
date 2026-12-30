module
public import Hasanvand.Double

/-! Independent audit for the doubled Kneser-complement proof of Hasanvand's Conjecture 4.1.
    Every headline statement is unfolded directly down to primitive `Fin n -> Fin n -> Prop`,
    `Reach`, `AtLeast`, and `List.Nodup`. -/
@[expose] public section
namespace AuditHasanvand
open Hasanvand

/-- Hasanvand's Conjecture 4.1, unfolded down to primitive `Fin n` graph predicates. -/
theorem audit_hasanvand_unfolded :
    ∀ C : Nat, ∃ (n : Nat) (G : Fin n → Fin n → Prop) (p q d : Nat),
      ((∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)) ∧
      (0 < n ∧ ∀ u v : Fin n, Reach G [] u v) ∧
      (∃ v w, v ≠ w ∧ ¬ G v w) ∧
      (∀ v : Fin n,
        (letI : DecidablePred (G v) := fun w => Classical.propDecidable (G v w)
         ((List.finRange n).filter (fun w => decide (G v w))).length) = d) ∧
      (∀ u v : Fin n, ∃ (f g : Fin n → Fin n),
        (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
        f u = v ∧ ∀ x y, G x y ↔ G (f x) (f y)) ∧
      ((∃ v w, v ≠ w ∧ ¬ G v w) ∧
        (∀ X : List (Fin n), X.Nodup → ∀ k, 2 ≤ k → AtLeast G X k → p * k ≤ q * X.length) ∧
        (∃ X : List (Fin n), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeast G X k ∧ p * k = q * X.length) ∧
        ∀ x y, G x y → ¬ ∀ X : List (Fin n), X.Nodup → ∀ k, 2 ≤ k →
          AtLeast (fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) X k →
          p * k ≤ q * X.length) ∧
      0 < q ∧ q < p ∧ C * p + q < q * d :=
  hasanvand_conjecture_4_1

/-- Exact toughness of `G_k`: `τ(G_k) = (n - k) / k`. -/
theorem audit_exact_toughness_Gk (k : Nat) (hk : 2 ≤ k) :
    ToughG (Gk k) (np k - k) k ∧ AttainedG (Gk k) (np k - k) k :=
  ⟨tough_Gk hk, attained_Gk hk⟩

/-- Exact edge-deletion toughness of `G_k`: `τ(G_k - e) = (2(n - k) - 1) / (2k)` for every edge. -/
theorem audit_exact_edge_drop_Gk (k : Nat) (hk : 2 ≤ k) (u v : VtxG k) (huv : Gk k u v) :
    ToughG (delEdgeG (Gk k) u v) (2 * (np k - k) - 1) (2 * k) ∧
    AttainedG (delEdgeG (Gk k) u v) (2 * (np k - k) - 1) (2 * k) :=
  exact_edge_drop_Gk hk huv

/-- Minimal toughness of the base Kneser complement `H_k`. -/
theorem audit_minimally_tough_Hk (k : Nat) (hk : 2 ≤ k) :
    MinimallyToughG (Hk k) (np k - Bp k - (k - 1)) k :=
  minimally_tough_Hk hk

/-- Minimal toughness of the 2-solid doubling `G_k = H_k[I_2]`. -/
theorem audit_minimally_tough_Gk (k : Nat) (hk : 2 ≤ k) :
    MinimallyToughG (Gk k) (np k - k) k :=
  minimally_tough_Gk hk

/-- Concrete sanity check at `k = 2`: `N = 5`, `n = 10`, `B = 3`, `d = 6`, `|V(G_2)| = 20`,
    `deg(G_2) = 12`, `τ(G_2) = 8 / 2 = 4`, `τ(G_2 - e) = 15 / 4`. -/
theorem audit_k2_params :
    Np 2 = 5 ∧ np 2 = 10 ∧ Bp 2 = 3 ∧ dp 2 = 6 ∧
    2 * np 2 = 20 ∧ 2 * dp 2 = 12 ∧ np 2 - 2 = 8 ∧ 2 * (np 2 - 2) - 1 = 15 := by
  decide

/-- Concrete sanity check at `k = 3`: `N = 11`, `n = 165`, `B = 10`, `d = 108`, `T = 54`, `δ = 216`. -/
theorem audit_k3_params :
    Np 3 = 11 ∧ np 3 = 165 ∧ Bp 3 = 10 ∧ dp 3 = 108 ∧
    Dp 3 3 = 153 ∧ np 3 - 3 = 162 ∧ 2 * dp 3 = 216 := by
  decide

end AuditHasanvand

#print axioms Hasanvand.hasanvand_conjecture_4_1
#print axioms Hasanvand.GkFin_properties
#print axioms Hasanvand.minimally_tough_Gk
#print axioms Hasanvand.exact_edge_drop_Gk
#print axioms Hasanvand.tough_Gk
#print axioms Hasanvand.attained_Gk
#print axioms Hasanvand.minimally_tough_Hk
#print axioms Hasanvand.tough_Hk
#print axioms Hasanvand.attained_Hk
#print axioms Hasanvand.edge_drop_Hk
#print axioms Hasanvand.base_cut_bound
#print axioms Hasanvand.D_ge_c_T
#print axioms Hasanvand.D_k_ge_half
#print axioms Hasanvand.hasanvand_arith
#print axioms AuditHasanvand.audit_hasanvand_unfolded
#print axioms AuditHasanvand.audit_exact_toughness_Gk
#print axioms AuditHasanvand.audit_exact_edge_drop_Gk
#print axioms AuditHasanvand.audit_minimally_tough_Hk
#print axioms AuditHasanvand.audit_minimally_tough_Gk
#print axioms AuditHasanvand.audit_k2_params
#print axioms AuditHasanvand.audit_k3_params
