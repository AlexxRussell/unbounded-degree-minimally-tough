module
public import Hasanvand.Defs
public import Hasanvand.Binom

/-! Section 1, 3, and 4 results for the Kneser-complement base graph
    `H_k = complement(KG(k(k+1)-1, k))`: simplicity, regularity, connectivity,
    vertex-transitivity, exact disjoint-support cut bound `D(c)`, exact toughness
    `t = (n - B - k + 1) / k`, and minimal toughness. -/
@[expose] public section
namespace Hasanvand

/-! ## Small `Std` helpers for `Nodup` and sorted lists -/

theorem nodup_get_eq {α : Type} {l : List α} (hn : l.Nodup) {i j : Fin l.length}
    (heq : l.get i = l.get j) : i = j := by
  apply Classical.byContradiction; intro hne
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    by_cases h : i.val < j.val
    · exact Or.inl h
    · exact Or.inr (by
        apply Classical.byContradiction; intro h2
        exact hne (Fin.ext (by omega)))
  rcases hlt_or with h | h
  · exact (List.pairwise_iff_getElem.mp hn i.val j.val i.isLt j.isLt h) (by simpa using heq)
  · exact (List.pairwise_iff_getElem.mp hn j.val i.val j.isLt i.isLt h) (by simpa using heq.symm)

theorem nodup_getElem_eq {α : Type} {l : List α} (hn : l.Nodup) {i j : Nat}
    {hi : i < l.length} {hj : j < l.length} (heq : l[i]'hi = l[j]'hj) : i = j := by
  have := nodup_get_eq hn (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simpa using heq)
  exact congrArg Fin.val this

theorem sorted_eq_of_mem_iff {N : Nat} :
    ∀ {l1 l2 : List (Fin N)},
      l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
    have : b ∈ ([] : List (Fin N)) := (h b).mpr (by simp)
    simp at this
  | a :: _, [], _, _, h => by
    have : a ∈ ([] : List (Fin N)) := (h a).mp (by simp)
    simp at this
  | a :: t1, b :: t2, hp1, hp2, h => by
    rw [List.pairwise_cons] at hp1 hp2
    have hab : a = b := by
      have ha : a ∈ b :: t2 := (h a).mp (by simp)
      have hb : b ∈ a :: t1 := (h b).mpr (by simp)
      rcases List.mem_cons.mp ha with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp hb with h2 | h2
        · exact h2.symm
        · exact False.elim (Nat.lt_asymm (hp2.1 a h1) (hp1.1 b h2))
    subst hab
    have htail : ∀ x, x ∈ t1 ↔ x ∈ t2 := by
      intro x
      constructor
      · intro hx1
        have hx2 := (h x).mp (by simp [hx1])
        rcases List.mem_cons.mp hx2 with rfl | ht2
        · exact False.elim (Nat.lt_irrefl _ (hp1.1 _ hx1))
        · exact ht2
      · intro hx2
        have hx1 := (h x).mpr (by simp [hx2])
        rcases List.mem_cons.mp hx1 with rfl | ht1
        · exact False.elim (Nat.lt_irrefl _ (hp2.1 _ hx2))
        · exact ht1
    rw [sorted_eq_of_mem_iff hp1.2 hp2.2 htail]

theorem two_k_le_Np {k : Nat} (hk : 2 ≤ k) : 2 * k ≤ Np k := by
  have := Np_sub_k_ge_k hk; omega

theorem k_le_np {k : Nat} (hk : 2 ≤ k) : k ≤ np k := by
  have h1 := choose_ge_n hk
  have h2 := two_k_le_Np hk
  omega

theorem nodup_of_sorted {N : Nat} {l : List (Fin N)} (hl : l.Pairwise (· < ·)) : l.Nodup :=
  hl.imp (fun h => Fin.ne_of_lt h)

/-! ## Intersection graph `H_k` on `KSub (Np k) k` -/

def intersects {N k : Nat} (a b : KSub N k) : Prop :=
  ∃ x, x ∈ a.val ∧ x ∈ b.val

def intersectsBool {N k : Nat} (a b : KSub N k) : Bool :=
  a.val.any (fun x => decide (x ∈ b.val))

theorem intersectsBool_iff {N k : Nat} (a b : KSub N k) :
    intersectsBool a b = true ↔ intersects a b := by
  simp [intersectsBool, intersects]

def Hk (k : Nat) (a b : KSub (Np k) k) : Prop :=
  a ≠ b ∧ intersects a b

def HkBool (k : Nat) (a b : KSub (Np k) k) : Bool :=
  decide (a ≠ b) && intersectsBool a b

theorem HkBool_iff (k : Nat) (a b : KSub (Np k) k) :
    HkBool k a b = true ↔ Hk k a b := by
  simp [HkBool, Hk, intersectsBool_iff]

theorem simple_Hk (k : Nat) : SimpleG (Hk k) := by
  refine ⟨fun _ h => h.1 rfl, ?_⟩
  rintro _ _ ⟨hne, x, hxa, hxb⟩
  exact ⟨hne.symm, x, hxb, hxa⟩

/-! ## Constructing `k`-subsets from sorted ground lists -/

def takeKSub {N : Nat} (s : List (Fin N)) (hs : s.Pairwise (· < ·))
    (k : Nat) (hk : k ≤ s.length) : KSub N k :=
  ⟨s.take k, List.length_take_of_le hk, hs.take⟩

theorem not_intersects_of_disj {N k : Nat} {a b : KSub N k} {s₁ s₂ : List (Fin N)}
    (ha : ∀ x ∈ a.val, x ∈ s₁) (hb : ∀ x ∈ b.val, x ∈ s₂)
    (hd : ∀ x ∈ s₁, x ∉ s₂) : ¬ intersects a b := by
  rintro ⟨x, hxa, hxb⟩
  exact hd x (ha x hxa) (hb x hxb)

theorem ne_of_disj {N k : Nat} (hk : 1 ≤ k) {a b : KSub N k} {s₁ s₂ : List (Fin N)}
    (ha : ∀ x ∈ a.val, x ∈ s₁) (hb : ∀ x ∈ b.val, x ∈ s₂)
    (hd : ∀ x ∈ s₁, x ∉ s₂) : a ≠ b := by
  intro heq
  subst heq
  cases hl : a.val with
  | nil => have := a.property.1; rw [hl] at this; simp at this; omega
  | cons x _ => exact hd x (ha x (by rw [hl]; simp)) (hb x (by rw [hl]; simp))

def blockSub {N : Nat} (lo k : Nat) (h : lo + k ≤ N) : KSub N k :=
  let s := (List.finRange N).filter (fun x => decide (lo ≤ x.val ∧ x.val < lo + k))
  have hsp : s.Pairwise (· < ·) := (finRange_pairwise_lt N).filter _
  have hlen : s.length = k := by
    let f : Fin k → Fin N := fun i => ⟨lo + i.val, by omega⟩
    have hnd : ((List.finRange k).map f).Nodup :=
      nodup_map_inj (List.nodup_finRange k) (fun _ _ hij => Fin.ext (by
        have := congrArg Fin.val hij; dsimp [f] at this; omega))
    apply Nat.le_antisymm
    · have hsub : ∀ x ∈ s, x ∈ (List.finRange k).map f := by
        intro x hx
        have hcond := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
        refine List.mem_map.mpr ⟨⟨x.val - lo, by omega⟩, List.mem_finRange _, Fin.ext ?_⟩
        dsimp [f]; omega
      have hle := nodup_len_le_of_subset (nodup_of_sorted hsp) hsub
      simpa [List.length_map] using hle
    · have hsub : ∀ x ∈ (List.finRange k).map f, x ∈ s := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp only [f, decide_eq_true_eq]; omega⟩
      have hle := nodup_len_le_of_subset hnd hsub
      simpa [List.length_map] using hle
  ⟨s, hlen, hsp⟩

theorem mem_blockSub_iff {N lo k : Nat} {h : lo + k ≤ N} {x : Fin N} :
    x ∈ (blockSub lo k h).val ↔ lo ≤ x.val ∧ x.val < lo + k := by
  simp [blockSub]

theorem noncomplete_Hk {k : Nat} (hk : 2 ≤ k) : NoncompleteG (Hk k) := by
  have h2k : 2 * k ≤ Np k := two_k_le_Np hk
  let a := blockSub (N := Np k) 0 k (by omega)
  let b := blockSub (N := Np k) k k (by omega)
  have hdisj : ∀ x ∈ a.val, x ∉ b.val := by
    intro x hxa hxb
    rw [mem_blockSub_iff] at hxa hxb
    omega
  refine ⟨a, b, ne_of_disj (by omega) (fun _ h => h) (fun _ h => h) hdisj, ?_⟩
  rintro ⟨_, hint⟩
  exact not_intersects_of_disj (fun _ h => h) (fun _ h => h) hdisj hint

/-! ## Connectivity of the intersection graph on all `k`-subsets of any `s` -/

theorem reachIn_ksub_of_sub2 {N k : Nat} (hk : 2 ≤ k) {s : List (Fin N)}
    (hs : s.Pairwise (· < ·)) {R : List (KSub N k)}
    (hR : ∀ a : KSub N k, (∀ x ∈ a.val, x ∈ s) → a ∈ R)
    {a b : KSub N k} (ha : ∀ x ∈ a.val, x ∈ s) (hb : ∀ x ∈ b.val, x ∈ s) :
    ReachIn (fun u v : KSub N k => u ≠ v ∧ intersects u v) R a b := by
  by_cases hab : a = b
  · subst hab; exact .refl (hR a ha)
  by_cases hint : intersects a b
  · exact .step (.refl (hR a ha)) ⟨hab, hint⟩ (hR b hb)
  cases hax : a.val with
  | nil => have := a.property.1; rw [hax] at this; simp at this; omega
  | cons x atail =>
    cases hby : b.val with
    | nil => have := b.property.1; rw [hby] at this; simp at this; omega
    | cons y _ =>
      have hx_a : x ∈ a.val := by rw [hax]; simp
      have hy_b : y ∈ b.val := by rw [hby]; simp
      have hy_not_a : y ∉ atail := fun hm => hint ⟨y, by rw [hax]; simp [hm], hy_b⟩
      have hmid_sub : ∀ z ∈ y :: atail, z ∈ s := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hb z hy_b
        · exact ha z (by rw [hax]; exact List.mem_cons_of_mem _ hz')
      let midL := s.filter (fun z => decide (z ∈ y :: atail))
      have hmid_pw : midL.Pairwise (· < ·) := hs.filter _
      have hya_nd : (y :: atail).Nodup := by
        have han : atail.Nodup := by
          have hnd_a := nodup_of_sorted a.property.2
          rw [hax, List.nodup_cons] at hnd_a; exact hnd_a.2
        exact List.nodup_cons.mpr ⟨hy_not_a, han⟩
      have hmid_len : midL.length = k := by
        have hlen_ya : (y :: atail).length = k := by
          have := a.property.1; rw [hax] at this; simpa using this
        apply Nat.le_antisymm
        · have hle := nodup_len_le_of_subset (nodup_of_sorted hmid_pw)
            (fun z hz => decide_eq_true_eq.mp (List.mem_filter.mp hz).2)
          omega
        · have hle := nodup_len_le_of_subset (ys := midL) hya_nd
            (fun z hz => List.mem_filter.mpr ⟨hmid_sub z hz, decide_eq_true hz⟩)
          omega
      let mid : KSub N k := ⟨midL, hmid_len, hmid_pw⟩
      have hmid_mem : ∀ z, z ∈ mid.val ↔ z ∈ y :: atail := by
        intro z; simp only [mid, midL, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hmid_sub z h, h⟩⟩
      have hat_ne : atail ≠ [] := by
        intro hnil; have := a.property.1; rw [hax, hnil] at this; simp at this; omega
      obtain ⟨z0, hz0⟩ := List.exists_mem_of_ne_nil atail hat_ne
      have ham_ne : a ≠ mid := fun eq => hint ⟨y, eq ▸ (hmid_mem y).mpr (by simp), hy_b⟩
      have hmb_ne : mid ≠ b := fun eq => hint ⟨z0, by rw [hax]; simp [hz0], eq ▸ (hmid_mem z0).mpr (by simp [hz0])⟩
      have ham_int : intersects a mid := ⟨z0, by rw [hax]; simp [hz0], (hmid_mem z0).mpr (by simp [hz0])⟩
      have hmb_int : intersects mid b := ⟨y, (hmid_mem y).mpr (by simp), hy_b⟩
      have hmid_R : mid ∈ R := hR mid (fun z hz => hmid_sub z ((hmid_mem z).mp hz))
      exact .step (.step (.refl (hR a ha)) ⟨ham_ne, ham_int⟩ hmid_R) ⟨hmb_ne, hmb_int⟩ (hR b hb)

theorem connected_Hk {k : Nat} (hk : 2 ≤ k) : ConnectedG (Hk k) := by
  have hkN : 0 + k ≤ Np k := by have := two_k_le_Np hk; omega
  refine ⟨⟨blockSub 0 k hkN⟩, ?_⟩
  intro a b
  have hr := reachIn_ksub_of_sub2 hk (finRange_pairwise_lt (Np k))
    (R := allKSub (Np k) k) (fun u _ => mem_allKSub u) (a := a) (b := b)
    (fun x _ => List.mem_finRange x)
    (fun x _ => List.mem_finRange x)
  exact ReachG.of_reachIn (fun _ _ => by simp) hr

/-! ## Regularity and vertex-transitivity of `H_k` -/

theorem deg_Hk {k : Nat} (hk : 2 ≤ k) (a : KSub (Np k) k) :
    (letI : DecidablePred (Hk k a) := fun b => Classical.propDecidable (Hk k a b)
     ((allKSub (Np k) k).filter (fun b => decide (Hk k a b))).length) = dp k := by
  let pH : KSub (Np k) k → Bool := fun b => @decide (Hk k a b) (Classical.propDecidable _)
  let comp := (List.finRange (Np k)).filter (fun x => decide (x ∉ a.val))
  have hcomp_pw : comp.Pairwise (· < ·) := (finRange_pairwise_lt (Np k)).filter _
  have hcomp_len : comp.length = Np k - k := by
    have h := nodup_filter_compl_len (List.nodup_finRange (Np k))
      (nodup_of_sorted a.property.2) (fun x _ => List.mem_finRange x)
    rw [List.length_finRange, a.property.1] at h
    dsimp [comp]; omega
  let disj := toKSubList (k := k) comp hcomp_pw
  have hdisj_len : disj.length = choose (Np k - k) k := by
    rw [toKSubList_length, hcomp_len]
  have hdisj_nd : disj.Nodup := toKSubList_nodup _ _
  have hdisj_iff : ∀ b : KSub (Np k) k, b ∈ disj ↔ ¬ intersects a b := by
    intro b
    rw [mem_toKSubList_iff]
    constructor
    · intro hsub ⟨x, hxa, hxb⟩
      have := hsub x hxb
      simp only [comp, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
      exact this hxa
    · intro hn x hxb
      exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp; intro hxa; exact hn ⟨x, hxa, hxb⟩⟩
  let nonNbrs := a :: disj
  have ha_not_disj : a ∉ disj := by
    rw [hdisj_iff]
    cases hl : a.val with
    | nil => have := a.property.1; rw [hl] at this; simp at this; omega
    | cons x _ => intro h; exact h ⟨x, by rw [hl]; simp, by rw [hl]; simp⟩
  have hnn_nd : nonNbrs.Nodup := List.nodup_cons.mpr ⟨ha_not_disj, hdisj_nd⟩
  have hnn_iff : ∀ b, b ∈ nonNbrs ↔ ¬ Hk k a b := by
    intro b
    simp only [nonNbrs, List.mem_cons, hdisj_iff, Hk, not_and]
    constructor
    · rintro (rfl | hni)
      · exact fun h => False.elim (h rfl)
      · exact fun _ => hni
    · intro h
      by_cases hab : a = b
      · exact Or.inl hab.symm
      · exact Or.inr (h hab)
  have hpart := filter_len_add (xs := allKSub (Np k) k) pH
  have hneg : ((allKSub (Np k) k).filter (fun b => !pH b)).length = nonNbrs.length := by
    apply Nat.le_antisymm
    · exact nodup_len_le_of_subset ((allKSub_nodup _ _).filter _) (fun b hb => by
        have hf := (List.mem_filter.mp hb).2
        have hnot : ¬ Hk k a b := by
          intro hH; simp [pH, hH] at hf
        exact (hnn_iff b).mpr hnot)
    · exact nodup_len_le_of_subset hnn_nd (fun b hb =>
        List.mem_filter.mpr ⟨mem_allKSub b, by simp [pH, (hnn_iff b).mp hb]⟩)
  rw [allKSub_length] at hpart
  have hnn_len : nonNbrs.length = choose (Np k - k) k + 1 := by
    simp [nonNbrs, hdisj_len]
  change ((allKSub (Np k) k).filter pH).length = dp k
  unfold dp np
  omega

def sortKSub {N k : Nat} (l : List (Fin N)) (hn : l.Nodup) (hl : l.length = k) : KSub N k :=
  let s := (List.finRange N).filter (fun x => decide (x ∈ l))
  have hsp : s.Pairwise (· < ·) := (finRange_pairwise_lt N).filter _
  have hlen : s.length = k := by
    apply Nat.le_antisymm
    · have h := nodup_len_le_of_subset (nodup_of_sorted hsp)
        (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
      omega
    · have h := nodup_len_le_of_subset (ys := s) hn
        (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩)
      omega
  ⟨s, hlen, hsp⟩

theorem mem_sortKSub_iff {N k : Nat} {l : List (Fin N)} {hn : l.Nodup} {hl : l.length = k}
    {x : Fin N} : x ∈ (sortKSub l hn hl).val ↔ x ∈ l := by
  simp [sortKSub]

def liftPerm {N k : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y, f x = f y → x = y) (a : KSub N k) : KSub N k :=
  sortKSub (a.val.map f) (nodup_map_inj (nodup_of_sorted a.property.2) hinj)
    (by simp [a.property.1])

theorem mem_liftPerm_iff {N k : Nat} {f : Fin N → Fin N} {hinj : ∀ x y, f x = f y → x = y}
    {a : KSub N k} {y : Fin N} : y ∈ (liftPerm f hinj a).val ↔ ∃ x ∈ a.val, f x = y := by
  simp [liftPerm, mem_sortKSub_iff]

theorem liftPerm_comp {N k : Nat} {f g : Fin N → Fin N}
    (hf : ∀ x y, f x = f y → x = y) (hg : ∀ x y, g x = g y → x = y)
    (hgf : ∀ x, g (f x) = x) (a : KSub N k) :
    liftPerm g hg (liftPerm f hf a) = a := by
  apply Subtype.ext
  apply sorted_eq_of_mem_iff (liftPerm g hg (liftPerm f hf a)).property.2 a.property.2
  intro z
  rw [mem_liftPerm_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases mem_liftPerm_iff.mp hy with ⟨x, hx, rfl⟩
    simpa [hgf] using hx
  · intro hz
    exact ⟨f z, mem_liftPerm_iff.mpr ⟨z, hz, rfl⟩, hgf z⟩

def swapFin {N : Nat} (x y z : Fin N) : Fin N :=
  if z = x then y else if z = y then x else z

theorem swapFin_invol {N : Nat} (x y z : Fin N) : swapFin x y (swapFin x y z) = z := by
  unfold swapFin
  by_cases h1 : z = x
  · rw [h1]; by_cases h2 : y = x <;> simp [h2]
  · by_cases h2 : z = y
    · rw [h2]; simp
    · simp [h1, h2]

theorem swapFin_inj {N : Nat} (x y : Fin N) :
    ∀ a b, swapFin x y a = swapFin x y b → a = b := fun a b h => by
  have := congrArg (swapFin x y) h
  simpa [swapFin_invol] using this

theorem exists_perm_map_ksub {N k : Nat} (a b : KSub N k) :
    ∃ (f g : Fin N → Fin N),
      (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ x, f x ∈ b.val ↔ x ∈ a.val) := by
  suffices h : ∀ (m : Nat) (la lb : List (Fin N)),
      la.Nodup → lb.Nodup → la.length = lb.length →
      (la.filter (fun x => decide (x ∉ lb))).length = m →
      ∃ (f g : Fin N → Fin N),
        (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
        (∀ x, f x ∈ lb ↔ x ∈ la) by
    exact h _ a.val b.val (nodup_of_sorted a.property.2) (nodup_of_sorted b.property.2)
      (by rw [a.property.1, b.property.1]) rfl
  intro m
  induction m with
  | zero =>
    intro la lb hna hnb hlen hm
    have hsub : ∀ x ∈ la, x ∈ lb := by
      intro x hx
      apply Classical.byContradiction
      intro hxn
      have hmem : x ∈ la.filter (fun z => decide (z ∉ lb)) := List.mem_filter.mpr ⟨hx, by simp [hxn]⟩
      cases hf : la.filter (fun z => decide (z ∉ lb)) with
      | nil => rw [hf] at hmem; simp at hmem
      | cons _ _ => rw [hf] at hm; simp at hm
    have heq : ∀ x, x ∈ lb ↔ x ∈ la := by
      intro x; constructor
      · intro hxb
        apply Classical.byContradiction
        intro hxa
        have hle := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hxa, hna⟩) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxb
          · exact hsub z hz')
        simp only [List.length_cons] at hle; omega
      · exact hsub x
    exact ⟨id, id, fun _ => rfl, fun _ => rfl, heq⟩
  | succ m ih =>
    intro la lb hna hnb hlen hm
    cases hf : la.filter (fun x => decide (x ∉ lb)) with
    | nil => rw [hf] at hm; simp at hm
    | cons x rest =>
      have hx_mem : x ∈ la.filter (fun z => decide (z ∉ lb)) := by rw [hf]; simp
      have hx_a : x ∈ la := (List.mem_filter.mp hx_mem).1
      have hx_nb : x ∉ lb := decide_eq_true_eq.mp (List.mem_filter.mp hx_mem).2
      have hne_b : ∃ y ∈ lb, y ∉ la := by
        apply Classical.byContradiction
        intro hno
        have hsub : ∀ y ∈ lb, y ∈ la := fun y hy => Classical.byContradiction (fun hyn => hno ⟨y, hy, hyn⟩)
        have hle := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hx_nb, hnb⟩) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx_a
          · exact hsub z hz')
        simp only [List.length_cons] at hle; omega
      obtain ⟨y, hy_b, hy_na⟩ := hne_b
      let s := swapFin x y
      let la' := la.map s
      have hna' : la'.Nodup := nodup_map_inj hna (swapFin_inj x y)
      have hlen' : la'.length = lb.length := by simp [la', hlen]
      have hfilt' : (la'.filter (fun z => decide (z ∉ lb))).length = m := by
        have hndf : (la.filter (fun w => decide (w ∉ lb))).Nodup := hna.filter _
        rw [hf, List.nodup_cons] at hndf
        have hfx : ∀ z ∈ la, s z ∉ lb ↔ z ∈ rest := by
          intro z hz
          by_cases hzx : z = x
          · subst hzx
            have : s z = y := by simp [s, swapFin]
            rw [this]
            exact ⟨fun h => False.elim (h hy_b), fun hr => False.elim (hndf.1 hr)⟩
          · have hzy : z ≠ y := fun eq => hy_na (eq ▸ hz)
            have : s z = z := by simp [s, swapFin, hzx, hzy]
            rw [this]
            have : z ∈ la.filter (fun w => decide (w ∉ lb)) ↔ z ∈ rest := by
              rw [hf, List.mem_cons]; simp [hzx]
            rw [← this, List.mem_filter]; simp [hz]
        have hnd1 : (la'.filter (fun z => decide (z ∉ lb))).Nodup := hna'.filter _
        have hnd2 : (rest.map s).Nodup := nodup_map_inj hndf.2 (swapFin_inj x y)
        have hle1 : (la'.filter (fun z => decide (z ∉ lb))).length ≤ rest.length := by
          have := nodup_len_le_of_subset (ys := rest.map s) hnd1 (fun w hw => by
            rcases List.mem_map.mp (List.mem_filter.mp hw).1 with ⟨z, hz, rfl⟩
            exact List.mem_map.mpr ⟨z, (hfx z hz).mp (decide_eq_true_eq.mp (List.mem_filter.mp hw).2), rfl⟩)
          simpa [List.length_map] using this
        have hle2 : rest.length ≤ (la'.filter (fun z => decide (z ∉ lb))).length := by
          have := nodup_len_le_of_subset (ys := la'.filter (fun z => decide (z ∉ lb))) hnd2 (fun w hw => by
            rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
            have hza : z ∈ la := (List.mem_filter.mp (show z ∈ la.filter (fun u => decide (u ∉ lb)) by rw [hf]; simp [hz])).1
            exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z, hza, rfl⟩, by simp [(hfx z hza).mpr hz]⟩)
          simpa [List.length_map] using this
        rw [hf] at hm; simp at hm; omega
      obtain ⟨f', g', hgf', hfg', hmem'⟩ := ih la' lb hna' hnb hlen' hfilt'
      refine ⟨fun z => f' (s z), fun z => s (g' z), ?_, ?_, ?_⟩
      · intro z; simp only [s]; rw [hgf', swapFin_invol]
      · intro z; simp only [s]; rw [swapFin_invol, hfg']
      · intro z
        rw [hmem']
        constructor
        · intro hm'
          rcases List.mem_map.mp hm' with ⟨w, hw, heq⟩
          exact (swapFin_inj x y w z heq) ▸ hw
        · intro hz; exact List.mem_map.mpr ⟨z, hz, rfl⟩

theorem vertex_transitive_Hk (k : Nat) : VertexTransitiveG (Hk k) := by
  intro a b
  obtain ⟨f, g, hgf, hfg, hmap⟩ := exists_perm_map_ksub a b
  have hfi : ∀ x y, f x = f y → x = y := fun x y h => by have := congrArg g h; simpa [hgf] using this
  have hgi : ∀ x y, g x = g y → x = y := fun x y h => by have := congrArg f h; simpa [hfg] using this
  let lf := liftPerm (k := k) f hfi
  let lg := liftPerm (k := k) g hgi
  refine ⟨lf, lg, fun u => liftPerm_comp hfi hgi hgf u, fun u => liftPerm_comp hgi hfi hfg u, ?_, ?_⟩
  · apply Subtype.ext
    apply sorted_eq_of_mem_iff (lf a).property.2 b.property.2
    intro y
    rw [mem_liftPerm_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hmap x).mpr hx
    · intro hy; exact ⟨g y, (hmap (g y)).mp (by simpa [hfg] using hy), hfg y⟩
  · intro u v
    constructor
    · rintro ⟨hne, x, hxu, hxv⟩
      refine ⟨fun heq => hne (by
        have h1 : lg (lf u) = lg (lf v) := congrArg lg heq
        simp only [lg, lf] at h1
        rwa [liftPerm_comp hfi hgi hgf, liftPerm_comp hfi hgi hgf] at h1),
        f x, mem_liftPerm_iff.mpr ⟨x, hxu, rfl⟩, mem_liftPerm_iff.mpr ⟨x, hxv, rfl⟩⟩
    · rintro ⟨hne, _, hyu, hyv⟩
      rcases mem_liftPerm_iff.mp hyu with ⟨x1, hx1, rfl⟩
      rcases mem_liftPerm_iff.mp hyv with ⟨x2, hx2, heq⟩
      have hx : x1 = x2 := hfi x1 x2 heq.symm
      exact ⟨fun h => hne (congrArg lf h), x1, hx1, hx ▸ hx2⟩

/-! ## Exact disjoint-support cut bound `D(c)` (Section 1) -/

def suppOf {N k : Nat} (C : List (KSub N k)) : List (Fin N) :=
  (List.finRange N).filter (fun x => C.any (fun a => decide (x ∈ a.val)))

theorem mem_suppOf_iff {N k : Nat} {C : List (KSub N k)} {x : Fin N} :
    x ∈ suppOf C ↔ ∃ a ∈ C, x ∈ a.val := by
  simp [suppOf]

theorem suppOf_nodup {N k : Nat} (C : List (KSub N k)) : (suppOf C).Nodup :=
  nodup_of_sorted ((finRange_pairwise_lt N).filter _)

theorem suppOf_len_ge_k {N k : Nat} {C : List (KSub N k)} (hne : C ≠ []) :
    k ≤ (suppOf C).length := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C hne
  have hle := nodup_len_le_of_subset (nodup_of_sorted a.property.2)
    (fun _ hx => mem_suppOf_iff.mpr ⟨a, ha, hx⟩)
  simpa [a.property.1] using hle

theorem card_le_choose_supp {N k : Nat} {C : List (KSub N k)} (hn : C.Nodup) :
    C.length ≤ choose (suppOf C).length k :=
  card_supported_le hn (suppOf_nodup C) (fun a ha _ hx => mem_suppOf_iff.mpr ⟨a, ha, hx⟩)

theorem sum_disjoint_lens_le {α : Type} [DecidableEq α] {univ : List α} (hu : univ.Nodup) :
    ∀ (sets : List (List α)),
      (∀ s ∈ sets, s.Nodup) →
      (∀ s ∈ sets, ∀ x ∈ s, x ∈ univ) →
      sets.Pairwise (fun s₁ s₂ => ∀ x ∈ s₁, x ∉ s₂) →
      (sets.map List.length).sum ≤ univ.length
  | [], _, _, _ => by simp
  | s :: rest, hnd, hsub, hpw => by
    rw [List.pairwise_cons] at hpw
    have hs_nd : s.Nodup := hnd s (by simp)
    have hrest_nd : ∀ t ∈ rest, t.Nodup := fun t ht => hnd t (by simp [ht])
    let univ' := univ.filter (fun x => decide (x ∉ s))
    have hu' : univ'.Nodup := hu.filter _
    have hsub' : ∀ t ∈ rest, ∀ x ∈ t, x ∈ univ' := fun t ht x hx =>
      List.mem_filter.mpr ⟨hsub t (by simp [ht]) x hx, by
        simp; intro hxs; exact hpw.1 t ht x hxs hx⟩
    have ih := sum_disjoint_lens_le hu' rest hrest_nd hsub' hpw.2
    have hpart := nodup_filter_compl_len hu hs_nd (hsub s (by simp))
    change s.length + (rest.map List.length).sum ≤ univ.length
    change univ'.length + s.length = univ.length at hpart
    omega

theorem base_cut_bound {k : Nat} (hk : 2 ≤ k) {X : List (KSub (Np k) k)}
    (hXn : X.Nodup) (hXne : X ≠ []) :
    let c := (allComps (HkBool k) X).length
    1 ≤ c ∧ c ≤ k ∧ X.length ≤ choose (Np k - (c - 1) * k) k + (c - 1) ∧
    Dp k c ≤ np k - X.length := by
  let cs := allComps (HkBool k) X
  obtain ⟨hne, hnd, hsub, _, hclo, hcov, hpw, hsum_len⟩ :=
    allComps_spec (simple_Hk k) hXn (HkBool_iff k)
  have hc_ge1 : 1 ≤ cs.length := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil X hXne
    obtain ⟨C, hC, _⟩ := hcov u hu
    exact List.length_pos_of_mem hC
  let supps := cs.map suppOf
  have hsupps_pw : supps.Pairwise (fun s₁ s₂ => ∀ x ∈ s₁, x ∉ s₂) := by
    rw [List.pairwise_map]
    refine hpw.imp_of_mem ?_
    intro C₁ C₂ hC₁ hC₂ hdisj x hx1 hx2
    rcases mem_suppOf_iff.mp hx1 with ⟨a, ha, hxa⟩
    rcases mem_suppOf_iff.mp hx2 with ⟨b, hb, hxb⟩
    have hab : a ≠ b := fun eq => hdisj a ha (eq ▸ hb)
    have hba : b ∈ C₁ := hclo C₁ hC₁ a ha b (hsub C₂ hC₂ b hb) ⟨hab, x, hxa, hxb⟩
    exact hdisj b hba hb
  have hsum_supps : (supps.map List.length).sum ≤ Np k := by
    have h := sum_disjoint_lens_le (List.nodup_finRange (Np k)) supps
      (fun s hs => by rcases List.mem_map.mp hs with ⟨C, _, rfl⟩; exact suppOf_nodup C)
      (fun _ _ x _ => List.mem_finRange x) hsupps_pw
    simpa [List.length_finRange] using h
  let sizes := supps.map List.length
  have hsizes_ge : ∀ s ∈ sizes, k ≤ s := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨sp, hsp, rfl⟩
    rcases List.mem_map.mp hsp with ⟨C, hC, rfl⟩
    exact suppOf_len_ge_k (hne C hC)
  have hck : cs.length ≤ k := by
    have hmul : ∀ ls : List Nat, (∀ s ∈ ls, k ≤ s) → ls.length * k ≤ ls.sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hg
        simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
        have := ih (fun s hs => hg s (by simp [hs]))
        have := hg a (by simp)
        omega
    have h1 := hmul sizes hsizes_ge
    have hs_len : sizes.length = cs.length := by simp [sizes, supps]
    rw [hs_len] at h1
    have h2 : cs.length * k ≤ k * (k + 1) - 1 := Nat.le_trans h1 hsum_supps
    apply Classical.byContradiction; intro hgt
    have hk1 : k + 1 ≤ cs.length := by omega
    have h3 : (k + 1) * k ≤ cs.length * k := Nat.mul_le_mul_right k hk1
    rw [Nat.mul_comm (k + 1) k] at h3
    have hpos : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hX_le_sum : X.length ≤ (sizes.map (fun s => choose s k)).sum := by
    rw [← hsum_len]
    have heq : sizes.map (fun s => choose s k) =
        cs.map (fun C => choose (suppOf C).length k) := by
      simp [sizes, supps, List.map_map, Function.comp_def]
    rw [heq]
    have haux : ∀ ds : List (List (KSub (Np k) k)), (∀ C ∈ ds, C.Nodup) →
        (ds.map List.length).sum ≤ (ds.map (fun C => choose (suppOf C).length k)).sum := by
      intro ds; induction ds with
      | nil => intro _; simp
      | cons C rest ih =>
        intro hd
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (card_le_choose_supp (hd C (by simp)))
          (ih (fun D hD => hd D (by simp [hD])))
    exact haux cs hnd
  have hconv := sum_choose_le_of_sum_le (k := k) (M := Np k) (by omega) sizes
    (by simp [sizes, supps]; omega) hsizes_ge hsum_supps
  have hs_len : sizes.length = cs.length := by simp [sizes, supps]
  rw [hs_len] at hconv
  have hX_le := Nat.le_trans hX_le_sum hconv
  have hD_le : Dp k cs.length ≤ np k - X.length := by unfold Dp; omega
  exact ⟨hc_ge1, hck, hX_le, hD_le⟩

/-! ## Attaining cuts and exact toughness of `H_k` -/

theorem block_bound {k c : Nat} (hk : 2 ≤ k) (hc2 : c ≤ k) (i : Fin (c - 1)) :
    i.val * k + k ≤ Np k := by
  have h1 : (i.val + 1) * k ≤ (c - 1) * k := Nat.mul_le_mul_right k (by omega)
  have h2 : (c - 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
  have h3 : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
  rw [Nat.one_mul] at h3
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold Np; rw [Nat.mul_add, Nat.mul_one]
  have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
  omega

def attainingBase (k c : Nat) (hk : 2 ≤ k) (hc2 : c ≤ k) : List (KSub (Np k) k) :=
  let singletons := (List.finRange (c - 1)).map (fun i => blockSub (i.val * k) k (block_bound hk hc2 i))
  let tail := (List.finRange (Np k)).filter (fun x => decide ((c - 1) * k ≤ x.val))
  singletons ++ toKSubList (k := k) tail ((finRange_pairwise_lt (Np k)).filter _)

theorem attainingBase_spec {k c : Nat} (hk : 2 ≤ k) (hc1 : 1 ≤ c) (hc2 : c ≤ k) :
    let R := attainingBase k c hk hc2
    let S := (allKSub (Np k) k).filter (fun a => decide (a ∉ R))
    R.Nodup ∧ S.Nodup ∧
    R.length = choose (Np k - (c - 1) * k) k + (c - 1) ∧
    S.length = Dp k c ∧
    AtLeastG (Hk k) S c := by
  let singletons := (List.finRange (c - 1)).map (fun i => blockSub (i.val * k) k (block_bound hk hc2 i))
  let tail := (List.finRange (Np k)).filter (fun x => decide ((c - 1) * k ≤ x.val))
  have htp : tail.Pairwise (· < ·) := (finRange_pairwise_lt (Np k)).filter _
  let big := toKSubList (k := k) tail htp
  have hcm1_le : (c - 1) * k ≤ Np k := by
    have h2 : (c - 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
    have h3 : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
    rw [Nat.one_mul] at h3; unfold Np; rw [Nat.mul_add, Nat.mul_one]
    have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega); omega
  have htail_len : tail.length = Np k - (c - 1) * k := by
    let pref := (List.finRange (Np k)).filter (fun x => decide (x.val < (c - 1) * k))
    have hpart := filter_len_add (xs := List.finRange (Np k)) (fun x => decide ((c - 1) * k ≤ x.val))
    have hcomp : (List.finRange (Np k)).filter (fun x => !decide ((c - 1) * k ≤ x.val)) = pref := by
      apply List.filter_congr; intro x _; by_cases h : (c - 1) * k ≤ x.val <;> simp [h] <;> omega
    have hpref_len : pref.length = (c - 1) * k := by
      let f : Fin ((c - 1) * k) → Fin (Np k) := fun i => ⟨i.val, by omega⟩
      have hnd : ((List.finRange ((c - 1) * k)).map f).Nodup :=
        nodup_map_inj (List.nodup_finRange ((c - 1) * k))
          (fun _ _ hij => Fin.ext (by simpa [f] using congrArg Fin.val hij))
      apply Nat.le_antisymm
      · have := nodup_len_le_of_subset ((List.nodup_finRange (Np k)).filter (fun x => decide (x.val < (c - 1) * k)))
          (ys := (List.finRange ((c - 1) * k)).map f) (fun x hx => by
            have hlt := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
            exact List.mem_map.mpr ⟨⟨x.val, hlt⟩, List.mem_finRange _, rfl⟩)
        simpa [List.length_map] using this
      · have := nodup_len_le_of_subset (ys := pref) hnd (fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [f, i.isLt]⟩)
        simpa [List.length_map] using this
    rw [hcomp, hpref_len, List.length_finRange] at hpart
    dsimp [tail]; omega
  have hsing_nd : singletons.Nodup := by
    refine nodup_map_inj (List.nodup_finRange (c - 1)) ?_
    intro i j hij
    apply Classical.byContradiction; intro hne
    have hdisj : ∀ x ∈ (blockSub (i.val * k) k (block_bound hk hc2 i)).val,
        x ∉ (blockSub (j.val * k) k (block_bound hk hc2 j)).val := by
      intro x hx1 hx2
      rw [mem_blockSub_iff] at hx1 hx2
      by_cases hlt : i.val < j.val
      · have : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have hgt : j.val < i.val := by apply Classical.byContradiction; intro hge; exact hne (Fin.ext (by omega))
        have : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    exact ne_of_disj (by omega) (fun _ h => h) (fun _ h => h) hdisj hij
  have hsing_big_disj : ∀ a ∈ singletons, a ∉ big := by
    intro a ha hb
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    have hsub := (mem_toKSubList_iff tail htp _).mp hb
    have hne : (blockSub (i.val * k) k (block_bound hk hc2 i)).val ≠ [] := by
      intro hnil
      have := (blockSub (i.val * k) k (block_bound hk hc2 i)).property.1
      rw [hnil] at this; simp at this; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have h1 := mem_blockSub_iff.mp hx
    have h2 : (c - 1) * k ≤ x.val := decide_eq_true_eq.mp (List.mem_filter.mp (hsub x hx)).2
    have h3 : (i.val + 1) * k ≤ (c - 1) * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3; omega
  have hRn : (attainingBase k c hk hc2).Nodup := by
    change (singletons ++ big).Nodup
    rw [List.nodup_append]
    exact ⟨hsing_nd, toKSubList_nodup _ _, fun a ha b hb heq => hsing_big_disj a ha (heq ▸ hb)⟩
  have hRlen : (attainingBase k c hk hc2).length = choose (Np k - (c - 1) * k) k + (c - 1) := by
    change (singletons ++ big).length = _
    rw [List.length_append, toKSubList_length, htail_len]
    simp [singletons, Nat.add_comm]
  let S := (allKSub (Np k) k).filter (fun a => decide (a ∉ attainingBase k c hk hc2))
  have hSn : S.Nodup := (allKSub_nodup _ _).filter _
  have hSlen : S.length = Dp k c := by
    have h := nodup_filter_compl_len (allKSub_nodup (Np k) k) hRn (fun x _ => mem_allKSub x)
    rw [allKSub_length, hRlen] at h
    unfold Dp np
    have hsum := filter_len_add (xs := allKSub (Np k) k) (fun a => decide (a ∉ attainingBase k c hk hc2))
    have hneg : ((allKSub (Np k) k).filter (fun a => !decide (a ∉ attainingBase k c hk hc2))).length =
        (attainingBase k c hk hc2).length :=
      Nat.le_antisymm
        (nodup_len_le_of_subset ((allKSub_nodup _ _).filter _) (fun x hx => by
          have hm := (List.mem_filter.mp hx).2
          exact Classical.byContradiction (fun hxn => by simp [hxn] at hm)))
        (nodup_len_le_of_subset hRn (fun x hx =>
          List.mem_filter.mpr ⟨mem_allKSub x, by simp [hx]⟩))
    rw [allKSub_length, hneg, hRlen] at hsum
    change S.length + (choose (Np k - (c - 1) * k) k + (c - 1)) = choose (Np k) k at hsum
    omega
  have htail_cl : ∀ a ∈ big, ∀ b ∈ attainingBase k c hk hc2, Hk k a b → b ∈ big := by
    intro a ha b hb ⟨_, x, hxa, hxb⟩
    rcases List.mem_append.mp hb with hbs | hbb
    · rcases List.mem_map.mp hbs with ⟨i, _, rfl⟩
      have hx1 := decide_eq_true_eq.mp (List.mem_filter.mp ((mem_toKSubList_iff tail htp a).mp ha x hxa)).2
      have hx2 := mem_blockSub_iff.mp hxb
      have h3 : (i.val + 1) * k ≤ (c - 1) * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
    · exact hbb
  have hsing_iso : ∀ i : Fin (c - 1), ∀ b ∈ attainingBase k c hk hc2,
      ¬ Hk k (blockSub (i.val * k) k (block_bound hk hc2 i)) b := by
    intro i b hb ⟨hne, x, hxa, hxb⟩
    have hx1 := mem_blockSub_iff.mp hxa
    rcases List.mem_append.mp hb with hbs | hbb
    · rcases List.mem_map.mp hbs with ⟨j, _, rfl⟩
      have hx2 := mem_blockSub_iff.mp hxb
      by_cases hij : i = j
      · exact hne (by subst hij; rfl)
      · by_cases hlt : i.val < j.val
        · have : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have hgt : j.val < i.val := by apply Classical.byContradiction; intro hge; exact hij (Fin.ext (by omega))
          have : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hx2 := decide_eq_true_eq.mp (List.mem_filter.mp ((mem_toKSubList_iff tail htp b).mp hbb x hxb)).2
      have h3 : (i.val + 1) * k ≤ (c - 1) * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
  have htail_ge_k : k ≤ tail.length := by
    rw [htail_len]
    have h2 : (c - 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
    have h3 : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
    rw [Nat.one_mul] at h3; unfold Np; rw [Nat.mul_add, Nat.mul_one]
    have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega); omega
  let tailRep : KSub (Np k) k := takeKSub tail htp k htail_ge_k
  have htailRep_mem : tailRep ∈ big :=
    (mem_toKSubList_iff tail htp _).mpr (fun _ hx => List.mem_of_mem_take hx)
  let rep : Fin c → KSub (Np k) k := fun i =>
    if hi : i.val < c - 1 then blockSub (i.val * k) k (block_bound hk hc2 ⟨i.val, hi⟩)
    else tailRep
  have hrep_in : ∀ i, rep i ∈ attainingBase k c hk hc2 := by
    intro i; dsimp [rep]
    split
    · next hi =>
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨⟨i.val, hi⟩, List.mem_finRange _, rfl⟩))
    · exact List.mem_append.mpr (.inr htailRep_mem)
  have hnotS_iff : ∀ u, u ∉ S ↔ u ∈ attainingBase k c hk hc2 := fun u => by simp [S, mem_allKSub]
  have hreach_stay : ∀ u v, ReachG (Hk k) S u v →
      (u ∈ big → v ∈ big) ∧
      (∀ (i : Fin (c - 1)), u = blockSub (i.val * k) k (block_bound hk hc2 i) → v = u) := by
    intro u v hr
    induction hr with
    | refl _ => exact ⟨id, fun _ _ => rfl⟩
    | @step _ w' _ he hw ih =>
      refine ⟨fun hu => htail_cl _ (ih.1 hu) _ ((hnotS_iff _).mp hw) he, ?_⟩
      intro i hu
      have hmid := ih.2 i hu
      have he' : Hk k (blockSub (i.val * k) k (block_bound hk hc2 i)) w' := by
        rwa [← hu, ← hmid]
      exact False.elim (hsing_iso i w' ((hnotS_iff _).mp hw) he')
  have ha : AtLeastG (Hk k) S c := by
    refine ⟨rep, fun i => (hnotS_iff _).mpr (hrep_in i), ?_⟩
    intro i j hij hr
    by_cases hi : i.val < c - 1
    · have hstay := (hreach_stay _ _ hr).2 ⟨i.val, hi⟩ (by simp [rep, hi])
      by_cases hj : j.val < c - 1
      · simp only [rep, hi, hj, ↓reduceDIte] at hstay
        have hdisj : ∀ x ∈ (blockSub (j.val * k) k (block_bound hk hc2 ⟨j.val, hj⟩)).val,
            x ∉ (blockSub (i.val * k) k (block_bound hk hc2 ⟨i.val, hi⟩)).val := by
          intro x hx1 hx2
          rw [mem_blockSub_iff] at hx1 hx2
          by_cases hlt : i.val < j.val
          · have : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have hlt2 : j.val < i.val := by apply Classical.byContradiction; intro hge; exact hij (Fin.ext (by omega))
            have : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        exact ne_of_disj (by omega) (fun _ h => h) (fun _ h => h) hdisj hstay
      · simp only [rep, hi, hj, ↓reduceDIte] at hstay
        exact hsing_big_disj _ (List.mem_map.mpr ⟨⟨i.val, hi⟩, List.mem_finRange _, rfl⟩)
          (hstay ▸ htailRep_mem)
    · have hj : j.val < c - 1 := by omega
      have hstay := (hreach_stay _ _ hr).1 (by simp [rep, hi, htailRep_mem])
      simp only [rep, hj, ↓reduceDIte] at hstay
      exact hsing_big_disj _ (List.mem_map.mpr ⟨⟨j.val, hj⟩, List.mem_finRange _, rfl⟩) hstay
  exact ⟨hRn, hSn, hRlen, hSlen, ha⟩

theorem Dp_k_eq {k : Nat} (hk : 2 ≤ k) : Dp k k = np k - Bp k - (k - 1) := by
  unfold Dp Bp
  have hsub : Np k - (k - 1) * k = 2 * k - 1 := by
    unfold Np
    have : (k - 1) * k + 2 * k = k * (k + 1) := by
      rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega, Nat.mul_comm]
    omega
  rw [hsub]

theorem tough_Hk {k : Nat} (hk : 2 ≤ k) : ToughG (Hk k) (np k - Bp k - (k - 1)) k := by
  intro S hSn p hp ha
  let X := (allKSub (Np k) k).filter (fun a => decide (a ∉ S))
  have hXn : X.Nodup := (allKSub_nodup _ _).filter _
  have hSX : ∀ u, u ∉ S ↔ u ∈ X := fun u => by simp [X, mem_allKSub]
  have hXne : X ≠ [] := by
    obtain ⟨r, hr, _⟩ := ha
    exact List.ne_nil_of_mem ((hSX _).mp (hr ⟨0, by omega⟩))
  have hSlen : S.length = np k - X.length := by
    have hsum := filter_len_add (xs := allKSub (Np k) k) (fun a => decide (a ∉ S))
    have hneg : ((allKSub (Np k) k).filter (fun a => !decide (a ∉ S))).length = S.length :=
      Nat.le_antisymm
        (nodup_len_le_of_subset ((allKSub_nodup _ _).filter _) (fun x hx => by
          have hm := (List.mem_filter.mp hx).2
          exact Classical.byContradiction (fun hxn => by simp [hxn] at hm)))
        (nodup_len_le_of_subset hSn (fun x hx =>
          List.mem_filter.mpr ⟨mem_allKSub x, by simp [hx]⟩))
    rw [allKSub_length, hneg] at hsum
    change X.length + S.length = choose (Np k) k at hsum
    unfold np; omega
  have hp_le := atLeast_le_comps_exact (simple_Hk k) hXn (HkBool_iff k) hSX ha
  obtain ⟨_, hck, _, hD_le⟩ := base_cut_bound hk hXn hXne
  change p ≤ (allComps (HkBool k) X).length at hp_le
  rw [← Dp_k_eq hk, hSlen]
  by_cases hc_eq : (allComps (HkBool k) X).length = k
  · rw [hc_eq] at hp_le hD_le
    calc Dp k k * p ≤ Dp k k * k := Nat.mul_le_mul_left _ hp_le
      _ = k * Dp k k := Nat.mul_comm _ _
      _ ≤ k * (np k - X.length) := Nat.mul_le_mul_left k hD_le
  · have hc2 : 2 ≤ (allComps (HkBool k) X).length := by omega
    have h1 := D_ge_c_T hk hc2 (by omega : (allComps (HkBool k) X).length ≤ k - 1)
    have hDk_le_T : Dp k k ≤ np k - k := by
      rw [Dp_k_eq hk]
      have hBp : 1 ≤ Bp k := choose_pos (by omega)
      omega
    calc Dp k k * p ≤ Dp k k * (allComps (HkBool k) X).length := Nat.mul_le_mul_left _ hp_le
      _ ≤ (np k - k) * (allComps (HkBool k) X).length := Nat.mul_le_mul_right _ hDk_le_T
      _ = (allComps (HkBool k) X).length * (np k - k) := Nat.mul_comm _ _
      _ ≤ k * Dp k (allComps (HkBool k) X).length := h1
      _ ≤ k * (np k - X.length) := Nat.mul_le_mul_left k hD_le

theorem attained_Hk {k : Nat} (hk : 2 ≤ k) : AttainedG (Hk k) (np k - Bp k - (k - 1)) k := by
  obtain ⟨_, hSn, _, hSlen, ha⟩ := attainingBase_spec hk (by omega : 1 ≤ k) (Nat.le_refl k)
  exact ⟨_, hSn, k, hk, ha, by rw [hSlen, Dp_k_eq hk, Nat.mul_comm]⟩

/-- Extract `k - 1` pairwise disjoint `k`-subsets outside `a ∪ b` for any intersecting `a, b`. -/
theorem disjoint_blocks_outside {k : Nat} (hk : 2 ≤ k) {a b : KSub (Np k) k}
    (hint : intersects a b) :
    ∃ Ls : List (KSub (Np k) k),
      Ls.Nodup ∧ Ls.length = k - 1 ∧
      (∀ l ∈ Ls, ∀ x ∈ l.val, x ∉ a.val ∧ x ∉ b.val) ∧
      Ls.Pairwise (fun l₁ l₂ => ∀ x ∈ l₁.val, x ∉ l₂.val) := by
  obtain ⟨s, hsa, hsb⟩ := hint
  let outside := (List.finRange (Np k)).filter (fun x => decide (x ∉ a.val ∧ x ∉ b.val))
  have hop : outside.Pairwise (· < ·) := (finRange_pairwise_lt (Np k)).filter _
  have hout_len : k * (k - 1) ≤ outside.length := by
    let union := (List.finRange (Np k)).filter (fun x => decide (x ∈ a.val ∨ x ∈ b.val))
    have hpart := filter_len_add (xs := List.finRange (Np k))
      (fun x => decide (x ∉ a.val ∧ x ∉ b.val))
    have hcomp : (List.finRange (Np k)).filter (fun x => !decide (x ∉ a.val ∧ x ∉ b.val)) = union := by
      apply List.filter_congr; intro x _; by_cases h1 : x ∈ a.val <;> by_cases h2 : x ∈ b.val <;> simp [h1, h2]
    have hu_le : union.length ≤ 2 * k - 1 := by
      have hnd := (List.nodup_finRange (Np k)).filter (fun x => decide (x ∈ a.val ∨ x ∈ b.val))
      have hle := nodup_len_le_of_subset hnd (ys := a.val ++ b.val.erase s) (fun x hx => by
        rcases decide_eq_true_eq.mp (List.mem_filter.mp hx).2 with ha | hb
        · exact List.mem_append.mpr (.inl ha)
        · by_cases hxs : x = s
          · exact List.mem_append.mpr (.inl (hxs ▸ hsa))
          · exact List.mem_append.mpr (.inr (((nodup_of_sorted b.property.2).mem_erase_iff.mpr ⟨hxs, hb⟩))))
      have hl : (a.val ++ b.val.erase s).length = 2 * k - 1 := by
        rw [List.length_append, List.length_erase_of_mem hsb, a.property.1, b.property.1]; omega
      exact Nat.le_trans hle (Nat.le_of_eq hl)
    rw [hcomp, List.length_finRange] at hpart
    have hN : Np k = k * k + k - 1 := by unfold Np; rw [Nat.mul_add, Nat.mul_one]
    have hkk : k * (k - 1) = k * k - k := by rw [Nat.mul_sub, Nat.mul_one]
    have hpos : 2 * k ≤ k * k := by rw [Nat.mul_comm 2 k]; exact Nat.mul_le_mul_left k hk
    dsimp [outside]; omega
  let mkSeg : Fin (k - 1) → KSub (Np k) k := fun i =>
    let seg := (outside.drop (i.val * k)).take k
    have hlen : seg.length = k := by
      have h1 : (i.val + 1) * k ≤ k * (k - 1) := by
        rw [Nat.mul_comm k (k - 1)]; exact Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      apply List.length_take_of_le; rw [List.length_drop]; omega
    ⟨seg, hlen, (hop.drop).take⟩
  have hdisj : ∀ i j : Fin (k - 1), i ≠ j → ∀ x ∈ (mkSeg i).val, x ∉ (mkSeg j).val := by
    intro i j hij x hxi hxj
    have hmem_idx : ∀ (t : Nat) (y : Fin (Np k)), y ∈ (outside.drop t).take k →
        ∃ idx : Nat, ∃ h : idx < outside.length, t ≤ idx ∧ idx < t + k ∧ outside[idx]'h = y := by
      intro t y hy
      obtain ⟨p, hp, hpy⟩ := List.mem_iff_getElem.mp hy
      have h1 : p < k := Nat.lt_of_lt_of_le hp (List.length_take_le k (outside.drop t))
      have h3 : p < (outside.drop t).length := Nat.lt_of_lt_of_le hp (List.length_take_le' k (outside.drop t))
      rw [List.length_drop] at h3
      refine ⟨t + p, by omega, by omega, by omega, ?_⟩
      simpa [List.getElem_take, List.getElem_drop] using hpy
    obtain ⟨idx1, h1, h1lo, h1hi, heq1⟩ := hmem_idx (i.val * k) x hxi
    obtain ⟨idx2, h2, h2lo, h2hi, heq2⟩ := hmem_idx (j.val * k) x hxj
    have hidx : idx1 = idx2 := nodup_getElem_eq (nodup_of_sorted hop) (by rw [heq1, heq2])
    subst hidx
    by_cases hlt : i.val < j.val
    · have : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hgt : j.val < i.val := by apply Classical.byContradiction; intro hge; exact hij (Fin.ext (by omega))
      have : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  let Ls := (List.finRange (k - 1)).map mkSeg
  have hLn : Ls.Nodup := by
    refine nodup_map_inj (List.nodup_finRange (k - 1)) ?_
    intro i j hij
    apply Classical.byContradiction; intro hne
    have hne_s : (mkSeg i).val ≠ [] := by
      intro hnil; have := (mkSeg i).property.1; rw [hnil] at this; simp at this; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_s
    exact hdisj i j hne x hx (hij ▸ hx)
  refine ⟨Ls, hLn, by simp [Ls], ?_, ?_⟩
  · intro l hl x hx
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    exact decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_mem_drop (List.mem_of_mem_take hx))).2
  · rw [List.pairwise_map]
    exact (List.nodup_finRange (k - 1)).imp (fun hne x hx1 hx2 => hdisj _ _ hne x hx1 hx2)

theorem edge_drop_Hk {k : Nat} (hk : 2 ≤ k) {a b : KSub (Np k) k} (hab : Hk k a b) :
    ¬ ToughG (delEdgeG (Hk k) a b) (np k - Bp k - (k - 1)) k := by
  obtain ⟨hne, hint⟩ := hab
  obtain ⟨Ls, hLn, hLlen, hLab, hLpw⟩ := disjoint_blocks_outside hk hint
  let R := a :: b :: Ls
  have hdisj_ne : ∀ l ∈ Ls, l ≠ a ∧ l ≠ b := by
    intro l hl
    constructor
    · intro eq; subst eq
      cases hlL : l.val with
      | nil => have := l.property.1; rw [hlL] at this; simp at this; omega
      | cons x _ => exact (hLab l hl x (by rw [hlL]; simp)).1 (by rw [hlL]; simp)
    · intro eq; subst eq
      cases hlL : l.val with
      | nil => have := l.property.1; rw [hlL] at this; simp at this; omega
      | cons x _ => exact (hLab l hl x (by rw [hlL]; simp)).2 (by rw [hlL]; simp)
  have hRn : R.Nodup :=
    List.nodup_cons.mpr ⟨fun hm => by
      rcases List.mem_cons.mp hm with heq | hl
      · exact hne heq
      · exact (hdisj_ne a hl).1 rfl,
      List.nodup_cons.mpr ⟨fun hl => (hdisj_ne b hl).2 rfl, hLn⟩⟩
  have hRlen : R.length = k + 1 := by simp [R, hLlen]; omega
  let S := (allKSub (Np k) k).filter (fun u => decide (u ∉ R))
  have hSn : S.Nodup := (allKSub_nodup _ _).filter _
  have hSlen : S.length = np k - k - 1 := by
    have hsum := filter_len_add (xs := allKSub (Np k) k) (fun u => decide (u ∉ R))
    have hneg : ((allKSub (Np k) k).filter (fun u => !decide (u ∉ R))).length = R.length :=
      Nat.le_antisymm
        (nodup_len_le_of_subset ((allKSub_nodup _ _).filter _) (fun x hx => by
          have hm := (List.mem_filter.mp hx).2
          exact Classical.byContradiction (fun hxn => by simp [hxn] at hm)))
        (nodup_len_le_of_subset hRn (fun x hx =>
          List.mem_filter.mpr ⟨mem_allKSub x, by simp [hx]⟩))
    rw [allKSub_length, hneg, hRlen] at hsum
    change S.length + (k + 1) = choose (Np k) k at hsum
    unfold np; omega
  have hiso : ∀ u ∈ R, ∀ v ∈ R, ¬ delEdgeG (Hk k) a b u v := by
    intro u hu v hv ⟨⟨huv, x, hxu, hxv⟩, hne_e⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact huv rfl
      · rcases List.mem_cons.mp hv' with rfl | hvL
        · exact hne_e (Or.inl ⟨rfl, rfl⟩)
        · exact (hLab v hvL x hxv).1 hxu
    · rcases List.mem_cons.mp hu' with rfl | huL
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact hne_e (Or.inr ⟨rfl, rfl⟩)
        · rcases List.mem_cons.mp hv' with rfl | hvL
          · exact huv rfl
          · exact (hLab v hvL x hxv).2 hxu
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact (hLab u huL x hxu).1 hxv
        · rcases List.mem_cons.mp hv' with rfl | hvL
          · exact (hLab u huL x hxu).2 hxv
          · obtain ⟨i, hi⟩ := List.mem_iff_get.mp huL
            obtain ⟨j, hj⟩ := List.mem_iff_get.mp hvL
            by_cases hij : i = j
            · exact huv (by rw [← hi, ← hj, hij])
            · by_cases hlt : i.val < j.val
              · have := List.pairwise_iff_getElem.mp hLpw i.val j.val i.isLt j.isLt hlt
                have hi' : Ls[i.val]'i.isLt = u := hi
                have hj' : Ls[j.val]'j.isLt = v := hj
                exact this x (by rwa [hi']) (by rwa [hj'])
              · have hgt : j.val < i.val := by
                  apply Classical.byContradiction; intro hge; exact hij (Fin.ext (by omega))
                have := List.pairwise_iff_getElem.mp hLpw j.val i.val j.isLt i.isLt hgt
                have hi' : Ls[i.val]'i.isLt = u := hi
                have hj' : Ls[j.val]'j.isLt = v := hj
                exact this x (by rwa [hj']) (by rwa [hi'])
  have hnotS : ∀ u, u ∉ S ↔ u ∈ R := fun u => by simp [S, mem_allKSub]
  have ha : AtLeastG (delEdgeG (Hk k) a b) S (k + 1) := by
    refine ⟨fun i => R.get (i.cast hRlen.symm), fun i => (hnotS _).mpr (List.get_mem R _), ?_⟩
    intro i j hij hr
    have heq : ∀ x y, ReachG (delEdgeG (Hk k) a b) S x y → x = y := by
      intro x y h
      induction h with
      | refl _ => rfl
      | step h1 he hw ih =>
        have hxR : x ∈ R := (hnotS _).mp h1.live.1
        exact False.elim (hiso _ (ih ▸ hxR) _ ((hnotS _).mp hw) he)
    have hget := nodup_get_eq hRn (heq _ _ hr)
    exact hij (Fin.ext (by simpa using congrArg Fin.val hget))
  intro ht
  have hbd := ht S hSn (k + 1) (by omega) ha
  rw [hSlen] at hbd
  rw [Nat.mul_comm _ (k + 1)] at hbd
  have hlt := edge_drop_Hk_arith hk
  omega

theorem minimally_tough_Hk {k : Nat} (hk : 2 ≤ k) :
    MinimallyToughG (Hk k) (np k - Bp k - (k - 1)) k :=
  ⟨noncomplete_Hk hk, tough_Hk hk, attained_Hk hk, fun _ _ h => edge_drop_Hk hk h⟩

end Hasanvand
