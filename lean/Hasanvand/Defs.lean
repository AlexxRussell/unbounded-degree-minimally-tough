module
public import Std

/-! Core graph, toughness, regularity, vertex-transitivity, and isomorphism-transport
    definitions for the doubled Kneser-complement family (Hasanvand's Conjecture 4.1).
    The `Fin n` predicates `Simple`, `Noncomplete`, `deleteEdge`, `Reach`, `AtLeast`,
    `Tough`, `Attained`, and `MinimallyTough` match the standard cut-formula definitions. -/
@[expose] public section
namespace Hasanvand

/-! ## Generic definitions on any finite vertex type -/

section Generic
variable {α β : Type}

def SimpleG (G : α → α → Prop) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def NoncompleteG (G : α → α → Prop) : Prop :=
  ∃ v w, v ≠ w ∧ ¬ G v w

def delEdgeG (G : α → α → Prop) (x y : α) : α → α → Prop :=
  fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

/-- Reachability inside the subgraph obtained by deleting `X`. -/
inductive ReachG (G : α → α → Prop) (X : List α) : α → α → Prop where
  | refl {u} : u ∉ X → ReachG G X u u
  | step {u v w} : ReachG G X u v → G v w → w ∉ X → ReachG G X u w

/-- Reachability inside the induced subgraph on `R`. -/
inductive ReachIn (G : α → α → Prop) (R : List α) : α → α → Prop where
  | refl {u} : u ∈ R → ReachIn G R u u
  | step {u v w} : ReachIn G R u v → G v w → w ∈ R → ReachIn G R u w

def ConnectedG (G : α → α → Prop) : Prop :=
  Nonempty α ∧ ∀ u v : α, ReachG G [] u v

def AtLeastG (G : α → α → Prop) (X : List α) (k : Nat) : Prop :=
  ∃ r : Fin k → α, (∀ i, r i ∉ X) ∧
    (∀ i j, i ≠ j → ¬ ReachG G X (r i) (r j))

def ToughG (G : α → α → Prop) (p q : Nat) : Prop :=
  ∀ (X : List α), X.Nodup → ∀ k, 2 ≤ k → AtLeastG G X k →
    p * k ≤ q * X.length

def AttainedG (G : α → α → Prop) (p q : Nat) : Prop :=
  ∃ (X : List α), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeastG G X k ∧
    p * k = q * X.length

def MinimallyToughG (G : α → α → Prop) (p q : Nat) : Prop :=
  NoncompleteG G ∧ ToughG G p q ∧ AttainedG G p q ∧
    ∀ x y, G x y → ¬ ToughG (delEdgeG G x y) p q

def VertexTransitiveG (G : α → α → Prop) : Prop :=
  ∀ u v : α, ∃ (f g : α → α),
    (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    f u = v ∧ ∀ x y, G x y ↔ G (f x) (f y)

/-! ### Basic reachability lemmas -/

theorem ReachG.trans {G : α → α → Prop} {X : List α} {x y z : α}
    (a : ReachG G X x y) (b : ReachG G X y z) : ReachG G X x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact .step ih he hw

theorem ReachG.live {G : α → α → Prop} {X : List α} {x y : α}
    (a : ReachG G X x y) : x ∉ X ∧ y ∉ X := by
  induction a with
  | refl h => exact ⟨h, h⟩
  | step _ _ hw ih => exact ⟨ih.1, hw⟩

theorem ReachG.rev {G : α → α → Prop} {X : List α} {x y : α}
    (hs : SimpleG G) (a : ReachG G X x y) : ReachG G X y x := by
  induction a with
  | refl h => exact .refl h
  | step b he hw ih =>
    exact (ReachG.step (.refl hw) (hs.2 _ _ he) (live b).2).trans ih

theorem ReachG.mono_del {G : α → α → Prop} {X Y : List α} {x y : α}
    (h : ∀ u, u ∉ X → u ∉ Y) (a : ReachG G X x y) : ReachG G Y x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem ReachIn.trans {G : α → α → Prop} {R : List α} {x y z : α}
    (a : ReachIn G R x y) (b : ReachIn G R y z) : ReachIn G R x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact .step ih he hw

theorem ReachIn.live {G : α → α → Prop} {R : List α} {x y : α}
    (a : ReachIn G R x y) : x ∈ R ∧ y ∈ R := by
  induction a with
  | refl h => exact ⟨h, h⟩
  | step _ _ hw ih => exact ⟨ih.1, hw⟩

theorem ReachIn.rev {G : α → α → Prop} {R : List α} {x y : α}
    (hs : SimpleG G) (a : ReachIn G R x y) : ReachIn G R y x := by
  induction a with
  | refl h => exact .refl h
  | step b he hw ih =>
    exact (ReachIn.step (.refl hw) (hs.2 _ _ he) (live b).2).trans ih

theorem ReachIn.mono {G : α → α → Prop} {R S : List α} {x y : α}
    (h : ∀ u, u ∈ R → u ∈ S) (a : ReachIn G R x y) : ReachIn G S x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem ReachIn.of_reachG {G : α → α → Prop} {X R : List α} {x y : α}
    (h : ∀ u, u ∉ X → u ∈ R) (a : ReachG G X x y) : ReachIn G R x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem ReachG.of_reachIn {G : α → α → Prop} {X R : List α} {x y : α}
    (h : ∀ u, u ∈ R → u ∉ X) (a : ReachIn G R x y) : ReachG G X x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem ReachG.map_iso {G : α → α → Prop} {H : β → β → Prop}
    {X : List α} {Y : List β} {f : α → β} {x y : α}
    (hfX : ∀ u, u ∉ X → f u ∉ Y)
    (hfE : ∀ u v, G u v → H (f u) (f v))
    (a : ReachG G X x y) : ReachG H Y (f x) (f y) := by
  induction a with
  | refl hu => exact .refl (hfX _ hu)
  | step _ he hw ih => exact .step ih (hfE _ _ he) (hfX _ hw)

/-! ### Finite graph equivalence with `Nat.choose` / `List.Nodup` helpers -/

theorem nodup_map_inj {xs : List α} {f : α → β}
    (hn : xs.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hn.1 (hinj a b hfb.symm ▸ hb)

theorem nodup_length_le [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length :=
  hn.length_le_of_subset hsub

theorem pigeonhole_list [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length :=
  hn.length_le_of_subset hsub

theorem filter_len_add {xs : List α} (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem nodup_len_le_of_subset [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∈ ys := hsub a (by simp)
    have hrest : ∀ x ∈ l, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (eq : x = a) => hn.1 (eq ▸ hx))).mpr (hsub x (by simp [hx]))
    have hih := ih hn.2 hrest
    have hl := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem nodup_filter_compl_len [DecidableEq α] {univ X : List α}
    (hu : univ.Nodup) (hX : X.Nodup) (hsub : ∀ x ∈ X, x ∈ univ) :
    (univ.filter (fun x => decide (x ∉ X))).length + X.length = univ.length := by
  have hpart :
      (univ.filter (fun x => decide (x ∉ X))).length +
      (univ.filter (fun x => decide (x ∈ X))).length = univ.length := by
    have h1 := filter_len_add (xs := univ) (fun x => decide (x ∈ X))
    have h2 : univ.filter (fun x => !decide (x ∈ X)) = univ.filter (fun x => decide (x ∉ X)) := by
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ X <;> simp [hx]
    rw [h2] at h1
    omega
  have heq : (univ.filter (fun x => decide (x ∈ X))).length = X.length := by
    apply Nat.le_antisymm
    · exact nodup_len_le_of_subset (hu.filter _) (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    · exact nodup_len_le_of_subset hX (fun x hx => List.mem_filter.mpr ⟨hsub x hx, by simp [hx]⟩)
  omega

/-- Simpler BFS with `X.Nodup` and `next = X.filter ...` so `next.Nodup` is automatic. -/
def bfsAuxN [DecidableEq α] (adj : α → α → Bool) (X : List α) :
    Nat → List α → List α → List α
  | 0, visited, _ => visited
  | fuel + 1, visited, frontier =>
    if (X.filter (fun w => decide (w ∉ visited) && frontier.any (fun v => adj v w))).isEmpty then visited
    else bfsAuxN adj X fuel
      (visited ++ X.filter (fun w => decide (w ∉ visited) && frontier.any (fun v => adj v w)))
      (X.filter (fun w => decide (w ∉ visited) && frontier.any (fun v => adj v w)))

def bfsCompN [DecidableEq α] (adj : α → α → Bool) (X : List α) (u : α) : List α :=
  if u ∈ X then bfsAuxN adj X X.length [u] [u] else []

theorem bfsAuxN_closed [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool} {X : List α}
    (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) :
    ∀ fuel vis front,
      vis.Nodup →
      (∀ x ∈ vis, x ∈ X) →
      (∀ x ∈ front, x ∈ vis) →
      (∀ v ∈ vis, v ∉ front → ∀ w ∈ X, G v w → w ∈ vis) →
      X.length ≤ vis.length + fuel →
      ∀ v ∈ bfsAuxN adj X fuel vis front, ∀ w ∈ X, G v w →
        w ∈ bfsAuxN adj X fuel vis front
  | 0, vis, _, hn, hsub, _, _, hlen, _, _, w, hw, _ => by
    change w ∈ vis
    apply Classical.byContradiction
    intro hwn
    have h2 := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hwn, hn⟩) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hw
      · exact hsub y hy')
    simp only [List.length_cons] at h2
    omega
  | fuel + 1, vis, front, hn, hsub, hfv, hcl, hlen, v, hv, w, hw, hvw => by
    unfold bfsAuxN at hv ⊢
    by_cases he : (X.filter (fun w => decide (w ∉ vis) && front.any (fun u => adj u w))).isEmpty = true
    · simp only [he] at hv ⊢
      by_cases hvf : v ∈ front
      · apply Classical.byContradiction
        intro hwn
        have hmem : w ∈ X.filter (fun w => decide (w ∉ vis) && front.any (fun u => adj u w)) := by
          refine List.mem_filter.mpr ⟨hw, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hwn, List.any_eq_true.mpr ⟨v, hvf, (hadj v w).mpr hvw⟩⟩
        rw [List.isEmpty_iff] at he
        rw [he] at hmem
        simp at hmem
      · exact hcl v hv hvf w hw hvw
    · simp only [he] at hv ⊢
      let next := X.filter (fun w => decide (w ∉ vis) && front.any (fun u => adj u w))
      have hpos : 0 < next.length := by
        cases hnx : next with
        | nil => exact False.elim (he (by rw [List.isEmpty_iff]; exact hnx))
        | cons _ _ => simp
      have hnext_sub : ∀ x ∈ next, x ∈ X := fun x hx => (List.mem_filter.mp hx).1
      have hnext_disj : ∀ x ∈ vis, x ∉ next := by
        intro x hx hm
        have hp := (List.mem_filter.mp hm).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hp.1 hx
      have hnd_app : (vis ++ next).Nodup := by
        rw [List.nodup_append]
        exact ⟨hn, hXn.filter _, fun x hx y hy heq => hnext_disj x hx (heq ▸ hy)⟩
      have hsub_app : ∀ x ∈ vis ++ next, x ∈ X := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hsub x h1
        · exact hnext_sub x h2
      have hcl_app : ∀ a ∈ vis ++ next, a ∉ next → ∀ b ∈ X, G a b → b ∈ vis ++ next := by
        intro a ha han b hb hab
        have hav : a ∈ vis := (List.mem_append.mp ha).resolve_right han
        by_cases haf : a ∈ front
        · by_cases hbv : b ∈ vis
          · exact List.mem_append.mpr (.inl hbv)
          · refine List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hb, ?_⟩))
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hbv, List.any_eq_true.mpr ⟨a, haf, (hadj a b).mpr hab⟩⟩
        · exact List.mem_append.mpr (.inl (hcl a hav haf b hb hab))
      have hlen' : X.length ≤ (vis ++ next).length + fuel := by
        simp only [List.length_append]
        omega
      exact bfsAuxN_closed hXn hadj fuel (vis ++ next) next hnd_app hsub_app
        (fun x hx => List.mem_append.mpr (.inr hx)) hcl_app hlen' v hv w hw hvw

theorem bfsAuxN_mono [DecidableEq α] {adj : α → α → Bool} {X : List α} :
    ∀ fuel vis front x, x ∈ vis → x ∈ bfsAuxN adj X fuel vis front
  | 0, _, _, _, hx => hx
  | fuel + 1, vis, front, x, hx => by
    unfold bfsAuxN
    split
    · exact hx
    · exact bfsAuxN_mono fuel _ _ x (List.mem_append.mpr (.inl hx))

theorem bfsAuxN_sound [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool} {X : List α}
    (hadj : ∀ u v, adj u v = true ↔ G u v) (u : α) :
    ∀ fuel vis front,
      (∀ x ∈ vis, ReachIn G X u x) →
      (∀ x ∈ front, ReachIn G X u x) →
      ∀ x ∈ bfsAuxN adj X fuel vis front, ReachIn G X u x
  | 0, _, _, hv, _, x, hx => hv x hx
  | fuel + 1, vis, front, hv, hf, x, hx => by
    unfold bfsAuxN at hx
    split at hx
    · exact hv x hx
    · have hnext : ∀ y ∈ X.filter (fun w => decide (w ∉ vis) && front.any (fun v => adj v w)),
          ReachIn G X u y := by
        intro y hy
        have hm := List.mem_filter.mp hy
        have hp := Bool.and_eq_true _ _ |>.mp hm.2
        rcases List.any_eq_true.mp hp.2 with ⟨v, hvF, hvw⟩
        exact .step (hf v hvF) ((hadj v y).mp hvw) hm.1
      refine bfsAuxN_sound hadj u fuel _ _ ?_ hnext x hx
      intro y hy
      rcases List.mem_append.mp hy with h1 | h2
      · exact hv y h1
      · exact hnext y h2

theorem bfsAuxN_nodup [DecidableEq α] {adj : α → α → Bool} {X : List α}
    (hXn : X.Nodup) :
    ∀ fuel vis front, vis.Nodup → (bfsAuxN adj X fuel vis front).Nodup
  | 0, _, _, hv => hv
  | fuel + 1, vis, front, hv => by
    unfold bfsAuxN
    split
    · exact hv
    · apply bfsAuxN_nodup hXn
      rw [List.nodup_append]
      refine ⟨hv, hXn.filter _, ?_⟩
      intro x hx y hy heq
      subst heq
      have hp := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hy).2
      exact (decide_eq_true_eq.mp hp.1) hx

theorem bfsCompN_nodup [DecidableEq α] {adj : α → α → Bool} {X : List α}
    (hXn : X.Nodup) (u : α) : (bfsCompN adj X u).Nodup := by
  unfold bfsCompN
  split
  · exact bfsAuxN_nodup hXn _ _ _ (by simp)
  · exact .nil

theorem mem_bfsCompN_iff [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool} {X : List α}
    (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) {u w : α} (hu : u ∈ X) :
    w ∈ bfsCompN adj X u ↔ ReachIn G X u w := by
  unfold bfsCompN
  simp only [hu, ↓reduceIte]
  constructor
  · intro hw
    exact bfsAuxN_sound hadj u X.length [u] [u]
      (fun x hx => by have := List.mem_singleton.mp hx; subst x; exact .refl hu)
      (fun x hx => by have := List.mem_singleton.mp hx; subst x; exact .refl hu)
      w hw
  · intro hr
    induction hr with
    | refl _ => exact bfsAuxN_mono X.length [u] [u] u (by simp)
    | step _ he hw ih =>
      exact bfsAuxN_closed hXn hadj X.length [u] [u] (by simp)
        (fun x hx => by have := List.mem_singleton.mp hx; subst x; exact hu)
        (fun x hx => hx)
        (fun x hx hxf => False.elim (hxf hx))
        (by simp)
        _ ih _ hw he

/-- Greedy component decomposition of the induced subgraph on `X` (`X.Nodup`). -/
def compsAux [DecidableEq α] (adj : α → α → Bool) (X : List α) :
    Nat → List α → List (List α)
  | 0, _ => []
  | fuel + 1, rem =>
    match rem with
    | [] => []
    | u :: _ =>
      let C := bfsCompN adj X u
      C :: compsAux adj X fuel (rem.filter (fun w => decide (w ∉ C)))

def allComps [DecidableEq α] (adj : α → α → Bool) (X : List α) : List (List α) :=
  compsAux adj X X.length X

structure CompSpec (G : α → α → Prop) (X : List α) (cs : List (List α)) : Prop where
  nonempty : ∀ C ∈ cs, C ≠ []
  nodup_each : ∀ C ∈ cs, C.Nodup
  sub : ∀ C ∈ cs, ∀ x ∈ C, x ∈ X
  conn : ∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C, ReachIn G X x y
  closed : ∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ X, G x y → y ∈ C
  cover : ∀ x ∈ X, ∃ C ∈ cs, x ∈ C
  disj : cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂)

/-- Full component specification with `SimpleG G`. -/
theorem compsAux_spec [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool} {X : List α}
    (hs : SimpleG G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) :
    ∀ fuel rem, rem.Nodup → (∀ x ∈ rem, x ∈ X) →
      (∀ u ∈ rem, ∀ w ∈ X, ReachIn G X u w → w ∈ rem) →
      rem.length ≤ fuel →
      let cs := compsAux adj X fuel rem
      (∀ C ∈ cs, C ≠ []) ∧
      (∀ C ∈ cs, C.Nodup) ∧
      (∀ C ∈ cs, ∀ x ∈ C, x ∈ rem) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C, ReachIn G X x y) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ X, G x y → y ∈ C) ∧
      (∀ x ∈ rem, ∃ C ∈ cs, x ∈ C) ∧
      cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
      (cs.map List.length).sum = rem.length
  | 0, [], _, _, _, _ => by simp [compsAux]
  | 0, _ :: _, _, _, _, hlen => by simp at hlen
  | fuel + 1, [], _, _, _, _ => by simp [compsAux]
  | fuel + 1, u :: rest, hrn, hrsub, hrcl, hlen => by
    change
      let C := bfsCompN adj X u
      let cs := C :: compsAux adj X fuel ((u :: rest).filter (fun w => decide (w ∉ C)))
      (∀ C ∈ cs, C ≠ []) ∧
      (∀ C ∈ cs, C.Nodup) ∧
      (∀ C ∈ cs, ∀ x ∈ C, x ∈ u :: rest) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C, ReachIn G X x y) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ X, G x y → y ∈ C) ∧
      (∀ x ∈ u :: rest, ∃ C ∈ cs, x ∈ C) ∧
      cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
      (cs.map List.length).sum = (u :: rest).length
    let C := bfsCompN adj X u
    have huX : u ∈ X := hrsub u (by simp)
    have hiff : ∀ w, w ∈ C ↔ ReachIn G X u w := fun w => mem_bfsCompN_iff hXn hadj huX
    have huC : u ∈ C := (hiff u).mpr (.refl huX)
    have hCne : C ≠ [] := List.ne_nil_of_mem huC
    have hCn : C.Nodup := bfsCompN_nodup hXn u
    have hC_rem : ∀ w ∈ C, w ∈ u :: rest := by
      intro w hw
      have hr := (hiff w).mp hw
      exact hrcl u (by simp) w hr.live.2 hr
    let rem' := (u :: rest).filter (fun w => decide (w ∉ C))
    have hrem'_n : rem'.Nodup := hrn.filter _
    have hrem'_sub : ∀ x ∈ rem', x ∈ X := fun x hx => hrsub x (List.mem_filter.mp hx).1
    have hrem'_cl : ∀ a ∈ rem', ∀ b ∈ X, ReachIn G X a b → b ∈ rem' := by
      intro a ha b hb hab
      have hm := List.mem_filter.mp ha
      have hanC : a ∉ C := decide_eq_true_eq.mp hm.2
      refine List.mem_filter.mpr ⟨hrcl a hm.1 b hb hab, ?_⟩
      simp only [decide_eq_true_eq]
      intro hbC
      exact hanC ((hiff a).mpr (((hiff b).mp hbC).trans (hab.rev hs)))
    have hsum_split : C.length + rem'.length = (u :: rest).length := by
      have h1 := filter_len_add (xs := u :: rest) (fun w => decide (w ∈ C))
      have h2 : (u :: rest).filter (fun w => !decide (w ∈ C)) = rem' := by
        apply List.filter_congr; intro w _; by_cases hw : w ∈ C <;> simp [hw]
      have h3 : ((u :: rest).filter (fun w => decide (w ∈ C))).length = C.length := by
        apply Nat.le_antisymm
        · exact nodup_len_le_of_subset (hrn.filter _) (fun w hw => by simpa using (List.mem_filter.mp hw).2)
        · exact nodup_len_le_of_subset hCn (fun w hw => List.mem_filter.mpr ⟨hC_rem w hw, by simp [hw]⟩)
      rw [h2] at h1
      omega
    have hCpos : 0 < C.length := List.length_pos_of_mem huC
    have hlen' : rem'.length ≤ fuel := by omega
    obtain ⟨hne, hnd, hsub', hcon, hclo, hcov, hpw, hsum⟩ :=
      compsAux_spec hs hXn hadj fuel rem' hrem'_n hrem'_sub hrem'_cl hlen'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hCne
      · exact hne D hD'
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hCn
      · exact hnd D hD'
    · intro D hD x hx
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hC_rem x hx
      · exact (List.mem_filter.mp (hsub' D hD' x hx)).1
    · intro D hD x hx y hy
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact ((hiff x).mp hx).rev hs |>.trans ((hiff y).mp hy)
      · exact hcon D hD' x hx y hy
    · intro D hD x hx y hy hxy
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact (hiff y).mpr (.step ((hiff x).mp hx) hxy hy)
      · exact hclo D hD' x hx y hy hxy
    · intro x hx
      by_cases hxC : x ∈ C
      · exact ⟨C, List.mem_cons_self, hxC⟩
      · have hx' : x ∈ rem' := List.mem_filter.mpr ⟨hx, by simp [hxC]⟩
        obtain ⟨D, hD, hxD⟩ := hcov x hx'
        exact ⟨D, List.mem_cons_of_mem _ hD, hxD⟩
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro D hD x hxC hxD
      exact (decide_eq_true_eq.mp (List.mem_filter.mp (hsub' D hD x hxD)).2) hxC
    · change C.length + ((compsAux adj X fuel rem').map List.length).sum = (u :: rest).length
      omega

theorem allComps_spec [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool} {X : List α}
    (hs : SimpleG G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) :
    let cs := allComps adj X
    (∀ C ∈ cs, C ≠ []) ∧
    (∀ C ∈ cs, C.Nodup) ∧
    (∀ C ∈ cs, ∀ x ∈ C, x ∈ X) ∧
    (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C, ReachIn G X x y) ∧
    (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ X, G x y → y ∈ C) ∧
    (∀ x ∈ X, ∃ C ∈ cs, x ∈ C) ∧
    cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
    (cs.map List.length).sum = X.length :=
  compsAux_spec hs hXn hadj X.length X hXn (fun _ h => h) (fun _ _ _ hw _ => hw) (Nat.le_refl _)

/-- Count of components is at least the number of pairwise non-reachable representatives. -/
theorem atLeast_le_comps_exact [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool}
    {X S : List α} {k : Nat}
    (hs : SimpleG G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v)
    (hSX : ∀ u, u ∉ S ↔ u ∈ X)
    (ha : AtLeastG G S k) : k ≤ (allComps adj X).length := by
  obtain ⟨r, hr, hsep⟩ := ha
  obtain ⟨_, _, _, hcon, _, hcov, _, _⟩ := allComps_spec hs hXn hadj
  let cs := allComps adj X
  have hpick : ∀ i : Fin k, ∃ j : Fin cs.length, r i ∈ cs.get j := by
    intro i
    obtain ⟨C, hC, hmem⟩ := hcov (r i) ((hSX _).mp (hr i))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hC
    exact ⟨j, hj ▸ hmem⟩
  let f : Fin k → Fin cs.length := fun i => Classical.choose (hpick i)
  have hf : ∀ i, r i ∈ cs.get (f i) := fun i => Classical.choose_spec (hpick i)
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j heq
    apply Classical.byContradiction
    intro hne
    have hreach := hcon _ (List.get_mem cs (f i)) _ (hf i) _ (heq ▸ hf j)
    exact hsep i j hne (ReachG.of_reachIn (fun u hu => (hSX u).mpr hu) hreach)
  have hnd : ((List.finRange k).map f).Nodup := nodup_map_inj (List.nodup_finRange k) hinj
  have hle := nodup_len_le_of_subset hnd (fun x _ => List.mem_finRange x)
  simpa using hle

/-- Remove redundant `atLeast_le_comps`? Keep clean version using `hSX : ∀ u, u ∉ S ↔ u ∈ X`. -/
theorem mem_sub_of_pair_reach [DecidableEq α] {G : α → α → Prop} {adj : α → α → Bool}
    {X : List α} (hs : SimpleG G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v)
    {C : List α} (hC : C ∈ allComps adj X) {x y : α}
    (hx : x ∈ C) (hy : y ∈ X) (hr : ReachIn G X x y) : y ∈ C := by
  obtain ⟨_, _, _, _, hclo, _, _, _⟩ := allComps_spec hs hXn hadj
  induction hr with
  | refl _ => exact hx
  | step h1 he hw ih => exact hclo C hC _ (ih h1.live.2) _ hw he

end Generic

/-! ## Concrete `Fin n` definitions matching the standard problem statement -/

abbrev Rel (n : Nat) := Fin n → Fin n → Prop

def Simple {n : Nat} (G : Rel n) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def Noncomplete {n : Nat} (G : Rel n) : Prop :=
  ∃ v w, v ≠ w ∧ ¬ G v w

def deleteEdge {n : Nat} (G : Rel n) (x y : Fin n) : Rel n :=
  fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

inductive Reach {n : Nat} (G : Rel n) (X : List (Fin n)) : Fin n → Fin n → Prop where
  | refl {u} : u ∉ X → Reach G X u u
  | step {u v w} : Reach G X u v → G v w → w ∉ X → Reach G X u w

def Connected {n : Nat} (G : Rel n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reach G [] u v

def AtLeast {n : Nat} (G : Rel n) (X : List (Fin n)) (k : Nat) : Prop :=
  ∃ r : Fin k → Fin n, (∀ i, r i ∉ X) ∧
    (∀ i j, i ≠ j → ¬ Reach G X (r i) (r j))

def Tough {n : Nat} (G : Rel n) (p q : Nat) : Prop :=
  ∀ (X : List (Fin n)), X.Nodup → ∀ k, 2 ≤ k → AtLeast G X k →
    p * k ≤ q * X.length

def Attained {n : Nat} (G : Rel n) (p q : Nat) : Prop :=
  ∃ (X : List (Fin n)), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeast G X k ∧
    p * k = q * X.length

def MinimallyTough {n : Nat} (G : Rel n) (p q : Nat) : Prop :=
  Noncomplete G ∧ Tough G p q ∧ Attained G p q ∧
    ∀ x y, G x y → ¬ Tough (deleteEdge G x y) p q

noncomputable def Deg {n : Nat} (G : Rel n) (v : Fin n) : Nat :=
  letI : DecidablePred (G v) := fun w => Classical.propDecidable (G v w)
  ((List.finRange n).filter (fun w => decide (G v w))).length

def Regular {n : Nat} (G : Rel n) (d : Nat) : Prop :=
  ∀ v : Fin n, Deg G v = d

def VertexTransitive {n : Nat} (G : Rel n) : Prop :=
  ∀ u v : Fin n, ∃ (f g : Fin n → Fin n),
    (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    f u = v ∧ ∀ x y, G x y ↔ G (f x) (f y)

/-! ### Isomorphism transport from `α` to `Fin n` -/

section Transport
variable {α : Type} {n : Nat}

theorem map_inv_comp {α β : Type} (f : α → β) (g : β → α)
    (h : ∀ x, g (f x) = x) (xs : List α) : (xs.map f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

private theorem reachG_of_reach {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (_hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    {X : List (Fin n)} {i j : Fin n}
    (hr : Reach (fun u v => G (e u) (e v)) X i j) :
    ReachG G (X.map e) (e i) (e j) := by
  induction hr with
  | refl hu =>
    refine .refl (fun hm => ?_)
    rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
    have : k = i := by rw [← he k, heq, he]
    exact hu (this ▸ hk)
  | @step v w _ hadj hw ih =>
    refine .step ih hadj (fun hm => ?_)
    rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
    have : k = w := by rw [← he k, heq, he]
    exact hw (this ▸ hk)

private theorem reach_of_reachG {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (_he : ∀ i, inv (e i) = i)
    {Y : List α} {a b : α}
    (hr : ReachG G Y a b) :
    Reach (fun u v => G (e u) (e v)) (Y.map inv) (inv a) (inv b) := by
  induction hr with
  | refl hu =>
    refine .refl (fun hm => ?_)
    rcases List.mem_map.mp hm with ⟨c, hc, heq⟩
    have : c = a := by rw [← hinv c, heq, hinv]
    exact hu (this ▸ hc)
  | @step v w _ hadj hw ih =>
    refine .step ih (by simpa [hinv] using hadj) (fun hm => ?_)
    rcases List.mem_map.mp hm with ⟨c, hc, heq⟩
    have : c = w := by rw [← hinv c, heq, hinv]
    exact hw (this ▸ hc)

theorem transport_simple {G : α → α → Prop} {e : Fin n → α}
    (hs : SimpleG G) : Simple (fun u v => G (e u) (e v)) :=
  ⟨fun v => hs.1 (e v), fun _ _ h => hs.2 _ _ h⟩

theorem transport_noncomplete {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (hn : NoncompleteG G) :
    Noncomplete (fun u v => G (e u) (e v)) := by
  obtain ⟨a, b, hne, hna⟩ := hn
  exact ⟨inv a, inv b, fun heq => hne (by rw [← hinv a, heq, hinv b]), by simpa [hinv] using hna⟩

theorem transport_connected {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    (hc : ConnectedG G) : Connected (fun u v => G (e u) (e v)) := by
  obtain ⟨⟨a⟩, hconn⟩ := hc
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (inv a).isLt, ?_⟩
  intro u v
  simpa [he] using reach_of_reachG hinv he (Y := []) (hconn (e u) (e v))

theorem transport_tough {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    {p q : Nat} (ht : ToughG G p q) :
    Tough (fun u v => G (e u) (e v)) p q := by
  intro X hXn k hk ha
  obtain ⟨r, hr, hsep⟩ := ha
  have hnd : (X.map e).Nodup := nodup_map_inj hXn (fun i j hij => by rw [← he i, hij, he j])
  have ha' : AtLeastG G (X.map e) k := by
    refine ⟨fun i => e (r i), ?_, ?_⟩
    · intro i hm
      rcases List.mem_map.mp hm with ⟨j, hj, heq⟩
      have : j = r i := by rw [← he j, heq, he]
      exact hr i (this ▸ hj)
    · intro i j hij hrG
      have hback := reach_of_reachG hinv he hrG
      rw [map_inv_comp e inv he X, he, he] at hback
      exact hsep i j hij hback
  have hbd := ht (X.map e) hnd k hk ha'
  simpa [List.length_map] using hbd

theorem transport_attained {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    {p q : Nat} (hat : AttainedG G p q) :
    Attained (fun u v => G (e u) (e v)) p q := by
  obtain ⟨Y, hYn, k, hk, ⟨r, hr, hsep⟩, heq⟩ := hat
  have hnd : (Y.map inv).Nodup := nodup_map_inj hYn (fun a b hab => by rw [← hinv a, hab, hinv b])
  refine ⟨Y.map inv, hnd, k, hk, ⟨fun i => inv (r i), ?_, ?_⟩, by simpa [List.length_map] using heq⟩
  · intro i hm
    rcases List.mem_map.mp hm with ⟨a, ha, hfa⟩
    have : a = r i := by rw [← hinv a, hfa, hinv]
    exact hr i (this ▸ ha)
  · intro i j hij hrr
    have hfwd := reachG_of_reach hinv he hrr
    rw [map_inv_comp inv e hinv Y, hinv, hinv] at hfwd
    exact hsep i j hij hfwd

theorem transport_minTough {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    {p q : Nat} (hm : MinimallyToughG G p q) :
    MinimallyTough (fun u v => G (e u) (e v)) p q := by
  obtain ⟨hnc, ht, hat, hcrit⟩ := hm
  refine ⟨transport_noncomplete hinv hnc, transport_tough hinv he ht,
    transport_attained hinv he hat, ?_⟩
  intro x y hxy htd
  have hdel_eq : ∀ u v, delEdgeG G (e x) (e y) u v ↔
      deleteEdge (fun a b => G (e a) (e b)) x y (inv u) (inv v) := by
    intro u v
    simp only [delEdgeG, deleteEdge, hinv]
    constructor
    · rintro ⟨ha, hne⟩
      refine ⟨ha, fun d => hne ?_⟩
      rcases d with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [← hinv u, h1], by rw [← hinv v, h2]⟩
      · exact Or.inr ⟨by rw [← hinv u, h1], by rw [← hinv v, h2]⟩
    · rintro ⟨ha, hne⟩
      refine ⟨ha, fun d => hne ?_⟩
      rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨he _, he _⟩
      · exact Or.inr ⟨he _, he _⟩
  have hmap_del : ∀ {Z : List (Fin n)} {a b : Fin n},
      Reach (deleteEdge (fun u v => G (e u) (e v)) x y) Z a b →
      ReachG (delEdgeG G (e x) (e y)) (Z.map e) (e a) (e b) := by
    intro Z a b hrr
    induction hrr with
    | refl hu =>
      refine .refl (fun hm' => ?_)
      rcases List.mem_map.mp hm' with ⟨z, hz, heq⟩
      exact hu (by have : z = a := by rw [← he z, heq, he]
                   exact this ▸ hz)
    | @step v w _ hadj hw ih =>
      refine .step ih ((hdel_eq _ _).mpr (by simpa [he] using hadj)) (fun hm' => ?_)
      rcases List.mem_map.mp hm' with ⟨z, hz, heq⟩
      exact hw (by have : z = w := by rw [← he z, heq, he]
                   exact this ▸ hz)
  apply hcrit (e x) (e y) hxy
  intro Y hYn k hk ⟨r, hr, hsep⟩
  have hnd : (Y.map inv).Nodup := nodup_map_inj hYn (fun a b hab => by rw [← hinv a, hab, hinv b])
  have ha' : AtLeast (deleteEdge (fun a b => G (e a) (e b)) x y) (Y.map inv) k := by
    refine ⟨fun i => inv (r i), ?_, ?_⟩
    · intro i hm'
      rcases List.mem_map.mp hm' with ⟨a, ha, hfa⟩
      have : a = r i := by rw [← hinv a, hfa, hinv]
      exact hr i (this ▸ ha)
    · intro i j hij hrr
      have hfwd := hmap_del hrr
      rw [map_inv_comp inv e hinv Y, hinv, hinv] at hfwd
      exact hsep i j hij hfwd
  have hbd := htd (Y.map inv) hnd k hk ha'
  simpa [List.length_map] using hbd

theorem transport_regular [DecidableEq α] {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    {all : List α} {d : Nat}
    (hnd : all.Nodup) (hmem : ∀ a, a ∈ all)
    (hreg : ∀ a, (letI : DecidablePred (G a) := fun b => Classical.propDecidable (G a b);
      (all.filter (fun b => decide (G a b))).length) = d) :
    Regular (fun u v => G (e u) (e v)) d := by
  intro v
  unfold Deg
  let p1 : Fin n → Bool := fun w =>
    @decide (G (e v) (e w)) (Classical.propDecidable _)
  let p2 : α → Bool := fun b =>
    @decide (G (e v) b) (Classical.propDecidable _)
  have h1 : (all.filter p2).length = d := hreg (e v)
  have heq : ((List.finRange n).filter p1).length = (all.filter p2).length := by
    apply Nat.le_antisymm
    · have hnd' : (((List.finRange n).filter p1).map e).Nodup :=
        nodup_map_inj ((List.nodup_finRange n).filter _) (fun i j hij => by rw [← he i, hij, he j])
      have hle := nodup_len_le_of_subset (ys := all.filter p2) hnd' (fun b hb => by
        rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
        have hpred : G (e v) (e w) := by
          have := (List.mem_filter.mp hw).2
          simpa [p1] using this
        exact List.mem_filter.mpr ⟨hmem _, by simp [p2, hpred]⟩)
      simpa [List.length_map] using hle
    · have hnd' : ((all.filter p2).map inv).Nodup :=
        nodup_map_inj (hnd.filter _) (fun a b hab => by rw [← hinv a, hab, hinv b])
      have hle := nodup_len_le_of_subset (ys := (List.finRange n).filter p1) hnd' (fun w hw => by
        rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
        have hpred : G (e v) b := by
          have := (List.mem_filter.mp hb).2
          simpa [p2] using this
        exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [p1, hinv, hpred]⟩)
      simpa [List.length_map] using hle
  change ((List.finRange n).filter p1).length = d
  omega

theorem transport_vt {G : α → α → Prop} {e : Fin n → α} {inv : α → Fin n}
    (hinv : ∀ a, e (inv a) = a) (he : ∀ i, inv (e i) = i)
    (hvt : VertexTransitiveG G) : VertexTransitive (fun u v => G (e u) (e v)) := by
  intro u v
  obtain ⟨f, g, hgf, hfg, hfv, hiff⟩ := hvt (e u) (e v)
  refine ⟨fun x => inv (f (e x)), fun x => inv (g (e x)), ?_, ?_, ?_, ?_⟩
  · intro x; simp [hinv, hgf, he]
  · intro x; simp [hinv, hfg, he]
  · simp [hfv, he]
  · intro x y; simpa [hinv] using hiff (e x) (e y)

end Transport

end Hasanvand
