module
public import Hasanvand.Base

/-! Sections 3, 4, 5, and 6 results for the 2-solid doubled Kneser-complement graph
    `G_k = H_k[I_2]`: simplicity, regularity (`2d`), vertex-transitivity, connectivity,
    exact toughness `T = (n - k) / k`, exact edge-drop `τ(G_k - e) = T - 1 / (2k)` for
    every edge `e`, minimal toughness, and Hasanvand's Conjecture 4.1 on `Fin m`. -/
@[expose] public section
namespace Hasanvand

/-! ## The 2-solid doubling `G_k = H_k[I_2]` -/

abbrev VtxG (k : Nat) := KSub (Np k) k × Bool

def Gk (k : Nat) (u v : VtxG k) : Prop := Hk k u.1 v.1

def allG (k : Nat) : List (VtxG k) :=
  (allKSub (Np k) k).flatMap (fun a => [(a, false), (a, true)])

theorem flatMap_pair_nodup {k : Nat} (l : List (KSub (Np k) k)) (hl : l.Nodup) :
    (l.flatMap (fun a => [(a, false), (a, true)])).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ih hl.2⟩
    · intro hm
      rcases List.mem_cons.mp hm with h | h
      · cases h
      · rcases List.mem_flatMap.mp h with ⟨b, hb, hpair⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with h1 | h1 <;> (have heq : a = b := congrArg Prod.fst h1; exact hl.1 (heq ▸ hb))
    · intro hm
      rcases List.mem_flatMap.mp hm with ⟨b, hb, hpair⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with h1 | h1 <;> (have heq : a = b := congrArg Prod.fst h1; exact hl.1 (heq ▸ hb))

theorem flatMap_pair_len {k : Nat} (l : List (KSub (Np k) k)) :
    (l.flatMap (fun a => [(a, false), (a, true)])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, ih]; omega

theorem allG_nodup (k : Nat) : (allG k).Nodup :=
  flatMap_pair_nodup _ (allKSub_nodup _ _)

theorem allG_length (k : Nat) : (allG k).length = 2 * np k := by
  unfold allG np; rw [flatMap_pair_len, allKSub_length]

theorem mem_allG {k : Nat} (u : VtxG k) : u ∈ allG k := by
  unfold allG
  refine List.mem_flatMap.mpr ⟨u.1, mem_allKSub u.1, ?_⟩
  rcases u with ⟨a, α⟩; cases α <;> simp

theorem allG_compl_len {k : Nat} {S R : List (VtxG k)}
    (hSn : S.Nodup) (hRn : R.Nodup) (hiff : ∀ w, w ∈ R ↔ w ∉ S) :
    S.length + R.length = 2 * np k := by
  have hsum := filter_len_add (xs := allG k) (fun w => decide (w ∉ S))
  have h1 : ((allG k).filter (fun w => decide (w ∉ S))).length = R.length :=
    Nat.le_antisymm
      (nodup_len_le_of_subset ((allG_nodup k).filter _) (fun w hw =>
        (hiff w).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hw).2)))
      (nodup_len_le_of_subset hRn (fun w hw =>
        List.mem_filter.mpr ⟨mem_allG w, decide_eq_true ((hiff w).mp hw)⟩))
  have h2 : ((allG k).filter (fun w => !decide (w ∉ S))).length = S.length :=
    Nat.le_antisymm
      (nodup_len_le_of_subset ((allG_nodup k).filter _) (fun w hw =>
        Classical.byContradiction (fun hwn => by
          have := (List.mem_filter.mp hw).2; simp [hwn] at this)))
      (nodup_len_le_of_subset hSn (fun w hw =>
        List.mem_filter.mpr ⟨mem_allG w, by simp [hw]⟩))
  rw [h1, h2, allG_length] at hsum; omega

theorem simple_Gk (k : Nat) : SimpleG (Gk k) :=
  ⟨fun u => (simple_Hk k).1 u.1, fun u v h => (simple_Hk k).2 u.1 v.1 h⟩

theorem simple_delGk (k : Nat) (u v : VtxG k) : SimpleG (delEdgeG (Gk k) u v) :=
  ⟨fun x h => (simple_Gk k).1 x h.1, fun x y h =>
    ⟨(simple_Gk k).2 x y h.1, fun d => h.2 (d.elim (fun z => Or.inr ⟨z.2, z.1⟩) (fun z => Or.inl ⟨z.2, z.1⟩))⟩⟩

theorem noncomplete_Gk {k : Nat} (hk : 2 ≤ k) : NoncompleteG (Gk k) := by
  obtain ⟨a, b, hne, hna⟩ := noncomplete_Hk hk
  exact ⟨(a, false), (b, false), fun h => hne (congrArg Prod.fst h), hna⟩

theorem exists_nbr_Hk {k : Nat} (hk : 2 ≤ k) (a : KSub (Np k) k) :
    ∃ b : KSub (Np k) k, Hk k a b := by
  have hd := deg_Hk hk a
  have hpos : 0 < dp k := by
    have h1 := two_mul_dp_ge_np_sub_one hk
    have h2 := np_ge_10 hk
    omega
  let pH : KSub (Np k) k → Bool := fun b => @decide (Hk k a b) (Classical.propDecidable _)
  change ((allKSub (Np k) k).filter pH).length = dp k at hd
  cases hf : (allKSub (Np k) k).filter pH with
  | nil => rw [hf] at hd; simp at hd; omega
  | cons b _ =>
    have hm : b ∈ (allKSub (Np k) k).filter pH := by rw [hf]; simp
    have hp : pH b = true := (List.mem_filter.mp hm).2
    have hH : Hk k a b := by
      by_cases h : Hk k a b
      · exact h
      · simp [pH, h] at hp
    exact ⟨b, hH⟩

theorem connected_Gk {k : Nat} (hk : 2 ≤ k) : ConnectedG (Gk k) := by
  have hkN : 0 + k ≤ Np k := by have := two_k_le_Np hk; omega
  have hconnH := (connected_Hk hk).2
  refine ⟨⟨(blockSub (N := Np k) 0 k hkN, false)⟩, ?_⟩
  intro ⟨a, α⟩ ⟨b, β⟩
  by_cases hab : a = b
  · subst hab
    obtain ⟨c, hac⟩ := exists_nbr_Hk hk a
    exact .step (.step (.refl (by simp)) (show Gk k (a, α) (c, false) from hac) (by simp))
      (show Gk k (c, false) (a, β) from (simple_Hk k).2 a c hac) (by simp)
  · have haux : ∀ x y, ReachG (Hk k) [] x y → x ≠ y →
        ∀ γ δ, ReachG (Gk k) [] (x, γ) (y, δ) := by
      intro x y hr'
      induction hr' with
      | refl _ => intro hne'; exact False.elim (hne' rfl)
      | @step w v h1 he _ ih =>
        intro _ γ δ
        by_cases hxw : x = w
        · subst hxw
          exact .step (.refl (by simp)) (show Gk k (x, γ) (v, δ) from he) (by simp)
        · exact .step (ih hxw γ false) (show Gk k (w, false) (v, δ) from he) (by simp)
    exact haux a b (hconnH a b) hab α β

theorem deg_Gk {k : Nat} (hk : 2 ≤ k) (u : VtxG k) :
    (letI : DecidablePred (Gk k u) := fun v => Classical.propDecidable (Gk k u v)
     ((allG k).filter (fun v => decide (Gk k u v))).length) = 2 * dp k := by
  let pG : VtxG k → Bool := fun v => @decide (Gk k u v) (Classical.propDecidable _)
  let pH : KSub (Np k) k → Bool := fun a => @decide (Hk k u.1 a) (Classical.propDecidable _)
  have hd : ((allKSub (Np k) k).filter pH).length = dp k := deg_Hk hk u.1
  have hlen : ∀ l : List (KSub (Np k) k),
      ((l.flatMap (fun a => [(a, false), (a, true)])).filter pG).length = 2 * (l.filter pH).length := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons]
      by_cases h : Hk k u.1 a
      · have hp1 : pG (a, false) = true := @decide_eq_true (Hk k u.1 a) (Classical.propDecidable _) h
        have hp2 : pG (a, true) = true := @decide_eq_true (Hk k u.1 a) (Classical.propDecidable _) h
        have hp3 : pH a = true := @decide_eq_true (Hk k u.1 a) (Classical.propDecidable _) h
        simp [hp1, hp2, hp3, ih]; omega
      · have hp1 : pG (a, false) = false := @decide_eq_false (Hk k u.1 a) (Classical.propDecidable _) h
        have hp2 : pG (a, true) = false := @decide_eq_false (Hk k u.1 a) (Classical.propDecidable _) h
        have hp3 : pH a = false := @decide_eq_false (Hk k u.1 a) (Classical.propDecidable _) h
        simp [hp1, hp2, hp3, ih]
  change ((allG k).filter pG).length = 2 * dp k
  unfold allG; rw [hlen, hd]

theorem vertex_transitive_Gk (k : Nat) : VertexTransitiveG (Gk k) := by
  intro ⟨a, α⟩ ⟨b, β⟩
  obtain ⟨f, g, hgf, hfg, hfab, hiff⟩ := vertex_transitive_Hk k a b
  let flip : Bool → Bool := fun x => if α = β then x else !x
  have hflip_invol : ∀ x, flip (flip x) = x := by
    intro x; dsimp [flip]; by_cases h : α = β <;> cases x <;> simp [h]
  refine ⟨fun u => (f u.1, flip u.2), fun u => (g u.1, flip u.2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, γ⟩; simp [hgf, hflip_invol]
  · rintro ⟨x, γ⟩; simp [hfg, hflip_invol]
  · simp [hfab]; dsimp [flip]; cases α <;> cases β <;> simp
  · intro u v; exact hiff u.1 v.1

/-! ## Exact projection lemma from `G_k - S` to `H_k[X]` (Section 3) -/

def liftComp {k : Nat} (R : List (VtxG k)) (C : List (KSub (Np k) k)) : List (VtxG k) :=
  R.filter (fun u => decide (u.1 ∈ C))

theorem reachIn_lift_nonsing {k : Nat} {R : List (VtxG k)} {X : List (KSub (Np k) k)}
    (hXR : ∀ a ∈ X, ∃ u ∈ R, u.1 = a)
    {C : List (KSub (Np k) k)} (hCn : C.Nodup) (hC2 : 2 ≤ C.length)
    (hCsub : ∀ a ∈ C, a ∈ X)
    (hCconn : ∀ a ∈ C, ∀ b ∈ C, ReachIn (Hk k) X a b)
    {u v : VtxG k} (hu : u ∈ liftComp R C) (hv : v ∈ liftComp R C) :
    ReachIn (Gk k) R u v := by
  have huR : u ∈ R := (List.mem_filter.mp hu).1
  have huC : u.1 ∈ C := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
  have hvR : v ∈ R := (List.mem_filter.mp hv).1
  have hvC : v.1 ∈ C := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  have hdiff : ∀ (x y : VtxG k), x ∈ R → y ∈ R → x.1 ∈ C → y.1 ∈ C → x.1 ≠ y.1 →
      ReachIn (Gk k) R x y := by
    intro x y hxR hyR hxC hyC hne
    have haux : ∀ a b, ReachIn (Hk k) X a b →
        ∀ (p q : VtxG k), p ∈ R → q ∈ R → p.1 = a → q.1 = b → a ≠ b →
          ReachIn (Gk k) R p q := by
      intro a b hr'
      induction hr' with
      | refl _ => intro _ _ _ _ _ _ hne'; exact False.elim (hne' rfl)
      | @step w b h1 he hb ih =>
        intro p q hpR hqR hpa hqb _
        by_cases haw : a = w
        · subst haw
          exact .step (.refl hpR) (show Gk k p q by unfold Gk; rw [hpa, hqb]; exact he) hqR
        · obtain ⟨m, hmR, hmw⟩ := hXR w h1.live.2
          exact .step (ih p m hpR hmR hpa hmw haw)
            (show Gk k m q by unfold Gk; rw [hmw, hqb]; exact he) hqR
    exact haux x.1 y.1 (hCconn x.1 hxC y.1 hyC) x y hxR hyR rfl rfl hne
  by_cases hsame : u.1 = v.1
  · have hex : ∃ b ∈ C, b ≠ u.1 := by
      cases C with
      | nil => simp at hC2
      | cons x rest =>
        cases rest with
        | nil => simp at hC2
        | cons y _ =>
          by_cases hxu : x = u.1
          · rw [List.nodup_cons] at hCn
            exact ⟨y, by simp, fun hyu => hCn.1 (by simp [hxu, hyu])⟩
          · exact ⟨x, by simp, hxu⟩
    obtain ⟨b, hbC, hbne⟩ := hex
    obtain ⟨w, hwR, hwb⟩ := hXR b (hCsub b hbC)
    exact (hdiff u w huR hwR huC (hwb ▸ hbC) (by rw [hwb]; exact hbne.symm)).trans
      (hdiff w v hwR hvR (hwb ▸ hbC) hvC (by rw [hwb, ← hsame]; exact hbne))
  · exact hdiff u v huR hvR huC hvC hsame

theorem cov_sum_cap {k : Nat} (cap : List (KSub (Np k) k) → Nat) :
    ∀ (ds : List (List (KSub (Np k) k))) (l : List (VtxG k)),
      l.Nodup → (∀ u ∈ l, ∃ C ∈ ds, u.1 ∈ C) →
      (∀ C ∈ ds, (l.filter (fun u => decide (u.1 ∈ C))).length ≤ cap C) →
      l.length ≤ (ds.map cap).sum
  | [], l, _, hl, _ => by
    cases l with
    | nil => simp
    | cons u _ => obtain ⟨_, h, _⟩ := hl u (by simp); simp at h
  | C :: rest, l, hln, hl, hpc => by
    let l1 := l.filter (fun u => decide (u.1 ∈ C))
    let l2 := l.filter (fun u => decide (u.1 ∉ C))
    have hsplit : l1.length + l2.length = l.length := by
      have h1 := filter_len_add (xs := l) (fun u => decide (u.1 ∈ C))
      have h2 : l.filter (fun u => !decide (u.1 ∈ C)) = l2 := by
        apply List.filter_congr; intro u _; by_cases hu : u.1 ∈ C <;> simp [hu]
      rw [h2] at h1; exact h1
    have hih := cov_sum_cap cap rest l2 (hln.filter _)
      (fun u hu => by
        have hm := List.mem_filter.mp hu
        obtain ⟨D, hD, huD⟩ := hl u hm.1
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact False.elim ((decide_eq_true_eq.mp hm.2) huD)
        · exact ⟨D, hD', huD⟩)
      (fun D hD => Nat.le_trans (nodup_len_le_of_subset (ys := l.filter (fun u => decide (u.1 ∈ D)))
        ((hln.filter _).filter _) (fun u hu => by
          have hm := List.mem_filter.mp hu
          exact List.mem_filter.mpr ⟨(List.mem_filter.mp hm.1).1, hm.2⟩)) (hpc D (by simp [hD])))
    have h1 := hpc C (by simp)
    simp only [List.map_cons, List.sum_cons]
    change l1.length ≤ cap C at h1
    omega

theorem filter_len_le_pair {k : Nat} {l : List (VtxG k)} (hln : l.Nodup)
    {C : List (KSub (Np k) k)} (hC1 : C.length = 1) :
    (l.filter (fun u => decide (u.1 ∈ C))).length ≤ 2 := by
  cases hCl : C with
  | nil => rw [hCl] at hC1; simp at hC1
  | cons a rest =>
    cases rest with
    | cons _ _ => rw [hCl] at hC1; simp at hC1
    | nil =>
      have hle := nodup_len_le_of_subset (ys := [(a, false), (a, true)])
        (hln.filter (fun u => decide (u.1 ∈ C))) (fun w hw => by
          have hwC : w.1 ∈ C := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
          rw [hCl, List.mem_singleton] at hwC
          rcases w with ⟨b, β⟩; simp at hwC; subst hwC; cases β <;> simp)
      have hlen2 : ([(a, false), (a, true)] : List (VtxG k)).length = 2 := rfl
      have hsame : (l.filter (fun u => decide (u.1 ∈ C))).length = (l.filter (fun u => decide (u.1 = a))).length := by
        congr 1; apply List.filter_congr; intro u _; simp [hCl]
      rw [hCl] at hle
      omega

def projX {k : Nat} (R : List (VtxG k)) : List (KSub (Np k) k) :=
  (allKSub (Np k) k).filter (fun a => decide (a ∈ R.map Prod.fst))

theorem projX_nodup {k : Nat} (R : List (VtxG k)) : (projX R).Nodup :=
  (allKSub_nodup _ _).filter _

theorem mem_projX_iff {k : Nat} {R : List (VtxG k)} {a : KSub (Np k) k} :
    a ∈ projX R ↔ ∃ u ∈ R, u.1 = a := by
  simp [projX, mem_allKSub]

theorem projection_bound {k : Nat} {S : List (VtxG k)} {p : Nat}
    (ha : AtLeastG (Gk k) S p) :
    let R := (allG k).filter (fun u => decide (u ∉ S))
    let X := projX R
    let cs := allComps (HkBool k) X
    let q := (cs.filter (fun C => decide (2 ≤ C.length))).length
    X.Nodup ∧ R.length ≤ 2 * X.length ∧ p ≤ 2 * cs.length - q ∧
    (∀ u ∈ R, u.1 ∈ X) ∧ (∀ a ∈ X, ∃ u ∈ R, u.1 = a) := by
  let R := (allG k).filter (fun u => decide (u ∉ S))
  let X := projX R
  let cs := allComps (HkBool k) X
  let q := (cs.filter (fun C => decide (2 ≤ C.length))).length
  have hRn : R.Nodup := (allG_nodup k).filter _
  have hXn : X.Nodup := projX_nodup R
  have hR_to_X : ∀ u ∈ R, u.1 ∈ X := fun u hu => mem_projX_iff.mpr ⟨u, hu, rfl⟩
  have hX_to_R : ∀ a ∈ X, ∃ u ∈ R, u.1 = a := fun _ ha => mem_projX_iff.mp ha
  have hR_le_2X : R.length ≤ 2 * X.length := by
    have hle := nodup_len_le_of_subset (ys := X.flatMap (fun a => [(a, false), (a, true)])) hRn
      (fun u hu => List.mem_flatMap.mpr ⟨u.1, hR_to_X u hu, by rcases u with ⟨_, β⟩; cases β <;> simp⟩)
    rw [flatMap_pair_len] at hle; exact hle
  obtain ⟨hne, hnd, hsub, hcon, _, hcov, _, _⟩ := allComps_spec (simple_Hk k) hXn (HkBool_iff k)
  obtain ⟨r, hr, hsep⟩ := ha
  let reps := (List.finRange p).map r
  have hreps_nd : reps.Nodup := nodup_map_inj (List.nodup_finRange p) (fun i j hij =>
    Classical.byContradiction (fun hne' => hsep i j hne' (hij ▸ .refl (hr i))))
  have hreps_in_R : ∀ u ∈ reps, u ∈ R := fun u hu => by
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    exact List.mem_filter.mpr ⟨mem_allG _, decide_eq_true (hr i)⟩
  have hreps_sep : ∀ u ∈ reps, ∀ v ∈ reps, u ≠ v → ¬ ReachIn (Gk k) R u v := by
    intro u hu v hv hne' hrIn
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
    exact hsep i j (fun eq => hne' (by rw [eq]))
      (ReachG.of_reachIn (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2) hrIn)
  have hper : ∀ C ∈ cs, (reps.filter (fun u => decide (u.1 ∈ C))).length ≤ if 2 ≤ C.length then 1 else 2 := by
    intro C hC
    by_cases hC2 : 2 ≤ C.length
    · simp only [hC2, ↓reduceIte]
      apply Classical.byContradiction; intro hgt
      cases hf : reps.filter (fun u => decide (u.1 ∈ C)) with
      | nil => rw [hf] at hgt; simp at hgt
      | cons u rest =>
        cases rest with
        | nil => rw [hf] at hgt; simp at hgt
        | cons v _ =>
          have hndf := hreps_nd.filter (fun w => decide (w.1 ∈ C))
          rw [hf] at hndf
          have hndf' := (List.nodup_cons.mp hndf).1
          have hum : u ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
          have hvm : v ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
          have hrIn := reachIn_lift_nonsing hX_to_R (hnd C hC) hC2 (hsub C hC) (hcon C hC)
            (List.mem_filter.mpr ⟨hreps_in_R u (List.mem_filter.mp hum).1, (List.mem_filter.mp hum).2⟩)
            (List.mem_filter.mpr ⟨hreps_in_R v (List.mem_filter.mp hvm).1, (List.mem_filter.mp hvm).2⟩)
          exact hreps_sep u (List.mem_filter.mp hum).1 v (List.mem_filter.mp hvm).1
            (fun eq => hndf' (by simp [eq])) hrIn
    · simp only [hC2, ↓reduceIte]
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C (hne C hC)
      have hpos := List.length_pos_of_mem ha
      exact filter_len_le_pair hreps_nd (by omega)
  have hcap := cov_sum_cap (fun C => if 2 ≤ C.length then 1 else 2) cs reps hreps_nd
    (fun u hu => hcov u.1 (hR_to_X u (hreps_in_R u hu))) hper
  have hcap_eq : (cs.map (fun C => if 2 ≤ C.length then 1 else 2)).sum + q = 2 * cs.length := by
    have haux : ∀ ds : List (List (KSub (Np k) k)),
        (ds.map (fun C => if 2 ≤ C.length then 1 else 2)).sum +
        (ds.filter (fun C => decide (2 ≤ C.length))).length = 2 * ds.length := by
      intro ds; induction ds with
      | nil => simp
      | cons C rest ih =>
        by_cases h : 2 ≤ C.length <;> simp [h] at ih ⊢ <;> omega
    exact haux cs
  have hplen : reps.length = p := by simp [reps]
  refine ⟨hXn, hR_le_2X, ?_, hR_to_X, hX_to_R⟩
  change p ≤ 2 * cs.length - q
  omega

/-! ## Exact toughness, attainment, and minimal toughness of `G_k` (Sections 3, 4, 5) -/

theorem tough_Gk {k : Nat} (hk : 2 ≤ k) : ToughG (Gk k) (np k - k) k := by
  intro S hSn p hp ha
  let R := (allG k).filter (fun u => decide (u ∉ S))
  let X := projX R
  let cs := allComps (HkBool k) X
  let q := (cs.filter (fun C => decide (2 ≤ C.length))).length
  obtain ⟨hXn, hR_le, hp_le, hR_to_X, _⟩ := projection_bound ha
  have hRn : R.Nodup := (allG_nodup k).filter _
  have hSlen : S.length = 2 * np k - R.length := by
    have h := allG_compl_len hSn hRn (fun w => by simp [R, mem_allG]); omega
  have hXne : X ≠ [] := by
    obtain ⟨r, hr, _⟩ := ha
    exact List.ne_nil_of_mem (hR_to_X _ (List.mem_filter.mpr ⟨mem_allG _, decide_eq_true (hr ⟨0, by omega⟩)⟩))
  obtain ⟨_, hck, _, hD_le⟩ := base_cut_bound hk hXn hXne
  change cs.length ≤ k at hck
  change Dp k cs.length ≤ np k - X.length at hD_le
  by_cases hq0 : q = 0
  · obtain ⟨hne, _, _, _, _, _, _, hsum_len⟩ := allComps_spec (simple_Hk k) hXn (HkBool_iff k)
    have hX_eq_c : X.length = cs.length := by
      rw [← hsum_len]
      have hall1 : ∀ C ∈ cs, C.length = 1 := by
        intro C hC
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C (hne C hC)
        have hpos := List.length_pos_of_mem ha
        apply Classical.byContradiction; intro hne1
        have h2 : 2 ≤ C.length := by omega
        have hm : C ∈ cs.filter (fun D => decide (2 ≤ D.length)) := List.mem_filter.mpr ⟨hC, decide_eq_true h2⟩
        have := List.length_pos_of_mem hm
        change 0 < q at this
        omega
      have haux : ∀ ds : List (List (KSub (Np k) k)), (∀ C ∈ ds, C.length = 1) →
          (ds.map List.length).sum = ds.length := by
        intro ds; induction ds with
        | nil => intro _; simp
        | cons C rest ih =>
          intro h1; simp only [List.map_cons, List.sum_cons, List.length_cons, h1 C (by simp)]
          have := ih (fun D hD => h1 D (by simp [hD])); omega
      exact haux cs hall1
    have hSge : 2 * (np k - cs.length) ≤ S.length := by
      change R.length ≤ 2 * X.length at hR_le
      omega
    have hple : p ≤ 2 * cs.length := by
      change p ≤ 2 * cs.length - q at hp_le
      omega
    have h1 : (np k - k) * cs.length ≤ k * (np k - cs.length) := by
      have hck_n := k_le_np hk
      have hL : (np k - k) * cs.length = np k * cs.length - k * cs.length := Nat.sub_mul _ _ _
      have hR : k * (np k - cs.length) = k * np k - k * cs.length := Nat.mul_sub _ _ _
      rw [Nat.mul_comm k (np k)] at hR
      have : np k * cs.length ≤ np k * k := Nat.mul_le_mul_left _ hck
      omega
    calc (np k - k) * p ≤ (np k - k) * (2 * cs.length) := Nat.mul_le_mul_left _ hple
      _ = 2 * ((np k - k) * cs.length) := by ac_rfl
      _ ≤ 2 * (k * (np k - cs.length)) := Nat.mul_le_mul_left 2 h1
      _ = k * (2 * (np k - cs.length)) := by ac_rfl
      _ ≤ k * S.length := Nat.mul_le_mul_left k hSge
  · have hq1 : 1 ≤ q := by omega
    have hc2 : 2 ≤ cs.length := by
      change p ≤ 2 * cs.length - q at hp_le; omega
    have hple : p ≤ 2 * cs.length - 1 := by
      change p ≤ 2 * cs.length - q at hp_le; omega
    have hSge : 2 * Dp k cs.length ≤ S.length := by
      change R.length ≤ 2 * X.length at hR_le
      have : 2 * (np k - X.length) ≤ S.length := by omega
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hD_le) this
    have hDbound : (2 * cs.length - 1) * (np k - k) ≤ 2 * k * Dp k cs.length := by
      by_cases hceq : cs.length = k
      · rw [hceq]; exact D_k_ge_half hk
      · have := D_ge_c_T hk hc2 (by omega : cs.length ≤ k - 1)
        calc (2 * cs.length - 1) * (np k - k)
            ≤ (2 * cs.length) * (np k - k) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (cs.length * (np k - k)) := by ac_rfl
          _ ≤ 2 * (k * Dp k cs.length) := Nat.mul_le_mul_left 2 this
          _ = 2 * k * Dp k cs.length := by ac_rfl
    calc (np k - k) * p ≤ (np k - k) * (2 * cs.length - 1) := Nat.mul_le_mul_left _ hple
      _ = (2 * cs.length - 1) * (np k - k) := Nat.mul_comm _ _
      _ ≤ 2 * k * Dp k cs.length := hDbound
      _ = k * (2 * Dp k cs.length) := by ac_rfl
      _ ≤ k * S.length := Nat.mul_le_mul_left k hSge

theorem attained_Gk {k : Nat} (hk : 2 ≤ k) : AttainedG (Gk k) (np k - k) k := by
  have hbnd : ∀ i : Fin k, i.val * k + k ≤ Np k := fun i => by
    have h1 : (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    unfold Np; rw [Nat.mul_add, Nat.mul_one]; omega
  let blocks := (List.finRange k).map (fun i => blockSub (i.val * k) k (hbnd i))
  have hbn : blocks.Nodup := by
    refine nodup_map_inj (List.nodup_finRange k) (fun i j hij => Classical.byContradiction (fun hne => by
      have hdisj : ∀ x ∈ (blockSub (i.val * k) k (hbnd i)).val,
          x ∉ (blockSub (j.val * k) k (hbnd j)).val := by
        intro x hx1 hx2
        rw [mem_blockSub_iff] at hx1 hx2
        by_cases hlt : i.val < j.val
        · have : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have hgt : j.val < i.val := Classical.byContradiction (fun hge => hne (Fin.ext (by omega)))
          have : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact ne_of_disj (by omega) (fun _ h => h) (fun _ h => h) hdisj hij))
  let R := blocks.flatMap (fun a => [(a, false), (a, true)])
  have hRn : R.Nodup := flatMap_pair_nodup _ hbn
  have hRlen : R.length = 2 * k := by rw [flatMap_pair_len]; simp [blocks]
  let S := (allG k).filter (fun u => decide (u ∉ R))
  have hSn : S.Nodup := (allG_nodup k).filter _
  have hSlen : S.length = 2 * (np k - k) := by
    have h := allG_compl_len hSn hRn (fun w => by simp [S, mem_allG]); omega
  have hiso : ∀ u ∈ R, ∀ v ∈ R, ¬ Gk k u v := by
    intro u hu v hv ⟨hne, x, hxu, hxv⟩
    rcases List.mem_flatMap.mp hu with ⟨a, ha, hpu⟩
    rcases List.mem_flatMap.mp hv with ⟨b, hb, hpv⟩
    have hua : u.1 = a := by simp at hpu; rcases hpu with rfl | rfl <;> rfl
    have hvb : v.1 = b := by simp at hpv; rcases hpv with rfl | rfl <;> rfl
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    rw [hua] at hxu hne; rw [hvb] at hxv hne
    by_cases hij : i = j
    · exact hne (by subst hij; rfl)
    · have hx1 := mem_blockSub_iff.mp hxu
      have hx2 := mem_blockSub_iff.mp hxv
      by_cases hlt : i.val < j.val
      · have : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have hgt : j.val < i.val := Classical.byContradiction (fun hge => hij (Fin.ext (by omega)))
        have : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hnotS : ∀ u, u ∉ S ↔ u ∈ R := fun u => by simp [S, mem_allG]
  have ha : AtLeastG (Gk k) S (2 * k) := by
    refine ⟨fun i => R.get (i.cast hRlen.symm), fun i => (hnotS _).mpr (List.get_mem R _), ?_⟩
    intro i j hij hr
    have heq : ∀ x y, ReachG (Gk k) S x y → x = y := by
      intro x y h; induction h with
      | refl _ => rfl
      | @step w y h1 he hw ih =>
        exact False.elim (hiso w ((hnotS _).mp h1.live.2) y ((hnotS _).mp hw) he)
    have hget := nodup_get_eq hRn (heq _ _ hr)
    exact hij (Fin.ext (by simpa using congrArg Fin.val hget))
  exact ⟨S, hSn, 2 * k, by omega, ha, by rw [hSlen]; ac_rfl⟩

theorem edge_drop_Gk_upper {k : Nat} (hk : 2 ≤ k) {u v : VtxG k} (huv : Gk k u v) :
    ∃ (S : List (VtxG k)), S.Nodup ∧ S.length = 2 * (np k - k) - 1 ∧
      AtLeastG (delEdgeG (Gk k) u v) S (2 * k) := by
  obtain ⟨hne, hint⟩ := huv
  obtain ⟨Ls, hLn, hLlen, hLab, hLpw⟩ := disjoint_blocks_outside hk hint
  let R : List (VtxG k) := [u, (v.1, false), (v.1, true)] ++ Ls.flatMap (fun l => [(l, false), (l, true)])
  have hdisj_all : ∀ l ∈ Ls, l ≠ u.1 ∧ l ≠ v.1 := fun l hl =>
    ⟨fun eq => by
      have hne_l : l.val ≠ [] := by intro hnil; have := l.property.1; rw [hnil] at this; simp at this; omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l.val hne_l
      exact (hLab l hl x hx).1 (by rwa [← eq]),
     fun eq => by
      have hne_l : l.val ≠ [] := by intro hnil; have := l.property.1; rw [hnil] at this; simp at this; omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l.val hne_l
      exact (hLab l hl x hx).2 (by rwa [← eq])⟩
  have hLflat_nd := flatMap_pair_nodup Ls hLn
  have hRn : R.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, hLflat_nd, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨fun hm => hm.elim (fun h => hne (by simpa using congrArg Prod.fst h))
        (fun h => hne (by simpa using congrArg Prod.fst h)), by simp⟩
    · intro x hx y hy heq; subst heq
      rcases List.mem_flatMap.mp hy with ⟨l, hl, hp⟩
      have hxl : x.1 = l := by simp at hp; rcases hp with rfl | rfl <;> rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hdisj_all l hl).1 hxl.symm
      · exact (hdisj_all l hl).2 hxl.symm
      · exact (hdisj_all l hl).2 hxl.symm
  have hRlen : R.length = 2 * k + 1 := by
    simp only [R, List.length_append, flatMap_pair_len, hLlen]; simp; omega
  let S := (allG k).filter (fun w => decide (w ∉ R))
  have hSn : S.Nodup := (allG_nodup k).filter _
  have hSlen : S.length = 2 * (np k - k) - 1 := by
    have h := allG_compl_len hSn hRn (fun w => by simp [S, mem_allG])
    have := np_ge_10 hk; omega
  let repList := u :: v :: Ls.flatMap (fun l => [(l, false), (l, true)])
  have hrepl_len : repList.length = 2 * k := by
    simp only [repList, List.length_cons, flatMap_pair_len, hLlen]; omega
  have hrepl_sub : ∀ w ∈ repList, w ∈ R := fun w hw => by
    simp only [repList, List.mem_cons] at hw
    rcases hw with rfl | rfl | hm
    · simp [R]
    · rcases w with ⟨bw, βw⟩; cases βw <;> simp [R]
    · exact List.mem_append.mpr (.inr hm)
  have hrepl_nd : repList.Nodup :=
    List.nodup_cons.mpr ⟨fun hm => by
      simp only [List.mem_cons] at hm
      rcases hm with h1 | h1
      · exact hne (congrArg Prod.fst h1)
      · rcases List.mem_flatMap.mp h1 with ⟨l, hl, hp⟩
        exact (hdisj_all l hl).1 (by simp at hp; rcases hp with rfl | rfl <;> rfl),
      List.nodup_cons.mpr ⟨fun hm => by
        rcases List.mem_flatMap.mp hm with ⟨l, hl, hp⟩
        exact (hdisj_all l hl).2 (by simp at hp; rcases hp with rfl | rfl <;> rfl),
        hLflat_nd⟩⟩
  have hnotS : ∀ w, w ∉ S ↔ w ∈ R := fun w => by simp [S, mem_allG]
  have hstep_eq : ∀ x y, x ∈ R → y ∈ R → delEdgeG (Gk k) u v x y →
      (x = u ∧ y = (v.1, !v.2)) ∨ (x = (v.1, !v.2) ∧ y = u) := by
    intro x y hx hy ⟨⟨hxy_ne, z, hzx, hzy⟩, hne_e⟩
    have hcase : ∀ w ∈ R, w = u ∨ w = v ∨ w = (v.1, !v.2) ∨ ∃ l ∈ Ls, w.1 = l := fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases v with ⟨bv, βv⟩; cases βv <;> simp
        · rcases v with ⟨bv, βv⟩; cases βv <;> simp
      · rcases List.mem_flatMap.mp h2 with ⟨l, hl, hp⟩
        exact Or.inr (Or.inr (Or.inr ⟨l, hl, by simp at hp; rcases hp with rfl | rfl <;> rfl⟩))
    rcases hcase x hx with rfl | rfl | rfl | ⟨lx, hlx, hxl⟩
    · rcases hcase y hy with rfl | rfl | rfl | ⟨ly, hly, hyl⟩
      · exact False.elim (hxy_ne rfl)
      · exact False.elim (hne_e (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hyl] at hzy; exact False.elim ((hLab ly hly z hzy).1 hzx)
    · rcases hcase y hy with rfl | rfl | rfl | ⟨ly, hly, hyl⟩
      · exact False.elim (hne_e (Or.inr ⟨rfl, rfl⟩))
      · exact False.elim (hxy_ne rfl)
      · exact False.elim (hxy_ne rfl)
      · rw [hyl] at hzy; exact False.elim ((hLab ly hly z hzy).2 hzx)
    · rcases hcase y hy with rfl | rfl | rfl | ⟨ly, hly, hyl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hxy_ne rfl)
      · exact False.elim (hxy_ne rfl)
      · rw [hyl] at hzy; exact False.elim ((hLab ly hly z hzy).2 hzx)
    · rcases hcase y hy with rfl | rfl | rfl | ⟨ly, hly, hyl⟩
      · rw [hxl] at hzx; exact False.elim ((hLab lx hlx z hzx).1 hzy)
      · rw [hxl] at hzx; exact False.elim ((hLab lx hlx z hzx).2 hzy)
      · rw [hxl] at hzx; exact False.elim ((hLab lx hlx z hzx).2 hzy)
      · by_cases hll : lx = ly
        · exact False.elim (hxy_ne (by rw [hxl, hyl, hll]))
        · rw [hxl] at hzx; rw [hyl] at hzy
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hlx
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hly
          by_cases hij : i.val < j.val
          · have := List.pairwise_iff_getElem.mp hLpw i.val j.val i.isLt j.isLt hij
            have hi' : Ls[i.val]'i.isLt = lx := hi
            have hj' : Ls[j.val]'j.isLt = ly := hj
            exact False.elim (this z (by rw [hi']; exact hzx) (by rw [hj']; exact hzy))
          · have hgt : j.val < i.val := Classical.byContradiction (fun hge =>
              hll (by rw [← hi, ← hj]; exact congrArg Ls.get (Fin.ext (by omega))))
            have := List.pairwise_iff_getElem.mp hLpw j.val i.val j.isLt i.isLt hgt
            have hi' : Ls[i.val]'i.isLt = lx := hi
            have hj' : Ls[j.val]'j.isLt = ly := hj
            exact False.elim (this z (by rw [hj']; exact hzy) (by rw [hi']; exact hzx))
  have hreach_cl : ∀ x y, ReachG (delEdgeG (Gk k) u v) S x y →
      (x = y) ∨ (x = u ∧ y = (v.1, !v.2)) ∨ (x = (v.1, !v.2) ∧ y = u) := by
    intro x y hr; induction hr with
    | refl _ => exact Or.inl rfl
    | @step w y h1 he hw ih =>
      have hst := hstep_eq w y ((hnotS _).mp h1.live.2) ((hnotS _).mp hw) he
      rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hst
      · rcases hst with ⟨hbad, _⟩ | ⟨_, rfl⟩
        · exact False.elim (hne (by simpa using congrArg Prod.fst hbad.symm))
        · exact Or.inl rfl
      · rcases hst with ⟨_, rfl⟩ | ⟨hbad, _⟩
        · exact Or.inl rfl
        · exact False.elim (hne (by simpa using congrArg Prod.fst hbad))
  refine ⟨S, hSn, hSlen, fun i => repList.get (i.cast hrepl_len.symm),
    fun i => (hnotS _).mpr (hrepl_sub _ (List.get_mem _ _)), ?_⟩
  intro i j hij hr
  have hnot_opp : (v.1, !v.2) ∉ repList := by
    intro hm; simp only [repList, List.mem_cons] at hm
    rcases hm with h1 | h1 | h1
    · exact hne (by simpa using congrArg Prod.fst h1.symm)
    · have h2 := congrArg Prod.snd h1; rcases v with ⟨_, βv⟩; cases βv <;> simp at h2
    · rcases List.mem_flatMap.mp h1 with ⟨l, hl, hp⟩
      simp at hp
      exact (hdisj_all l hl).2 (by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm)
  rcases hreach_cl _ _ hr with heq | ⟨_, hbad⟩ | ⟨hbad, _⟩
  · have hget := nodup_get_eq hrepl_nd heq
    exact hij (Fin.ext (by simpa using congrArg Fin.val hget))
  · exact hnot_opp (hbad ▸ List.get_mem repList _)
  · exact hnot_opp (hbad ▸ List.get_mem repList _)

/-- Section 5 (exact lower bound): `τ(G_k - e) = T - 1/(2k) = (2(n - k) - 1) / (2k)`. -/
theorem edge_drop_Gk_lower {k : Nat} (hk : 2 ≤ k) {u v : VtxG k} (huv : Gk k u v) :
    ToughG (delEdgeG (Gk k) u v) (2 * (np k - k) - 1) (2 * k) := by
  intro S hSn p' hp' ha'
  apply Classical.byContradiction; intro hlt
  have hstrict : 2 * k * S.length < (2 * (np k - k) - 1) * p' := by omega
  have hltT : k * S.length < (np k - k) * p' := by
    have : 2 * (k * S.length) < 2 * ((np k - k) * p') := by
      calc 2 * (k * S.length) = 2 * k * S.length := by ac_rfl
        _ < (2 * (np k - k) - 1) * p' := hstrict
        _ ≤ (2 * (np k - k)) * p' := Nat.mul_le_mul_right p' (by omega)
        _ = 2 * ((np k - k) * p') := by ac_rfl
    omega
  let R := (allG k).filter (fun w => decide (w ∉ S))
  have hRn : R.Nodup := (allG_nodup k).filter _
  have hSlen : S.length = 2 * np k - R.length := by
    have h := allG_compl_len hSn hRn (fun w => by simp [R, mem_allG]); omega
  have hnotS : ∀ w, w ∉ S ↔ w ∈ R := fun w => by simp [R, mem_allG]
  have hdelS : SimpleG (delEdgeG (Gk k) u v) := simple_delGk k u v
  have hbridge : u ∉ S ∧ v ∉ S ∧ ¬ ReachG (delEdgeG (Gk k) u v) S u v := by
    have hnot_at : ¬ AtLeastG (Gk k) S p' := fun ha =>
      Nat.not_lt_of_ge (tough_Gk hk S hSn p' hp' ha) hltT
    have hneed : ¬ (u ∉ S → v ∉ S → ReachG (delEdgeG (Gk k) u v) S u v) := by
      intro hpth; apply hnot_at
      obtain ⟨r, hr, hsep⟩ := ha'
      have hlift : ∀ a b, ReachG (Gk k) S a b → ReachG (delEdgeG (Gk k) u v) S a b := by
        intro a b hrr; induction hrr with
        | refl hw => exact .refl hw
        | @step b c _ he hw ih =>
          by_cases hde : (b = u ∧ c = v) ∨ (b = v ∧ c = u)
          · rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ih.trans (hpth ih.live.2 hw)
            · exact ih.trans ((hpth hw ih.live.2).rev hdelS)
          · exact .step ih ⟨he, hde⟩ hw
      refine ⟨r, hr, fun i j hij hrr => hsep i j hij (hlift _ _ hrr)⟩
    exact ⟨fun hu => hneed (fun h _ => False.elim (h hu)),
           fun hv => hneed (fun _ h => False.elim (h hv)),
           fun hpth => hneed (fun _ _ => hpth)⟩
  obtain ⟨huS, hvS, hsep_uv⟩ := hbridge
  let X := projX R
  let cs := allComps (HkBool k) X
  let q := (cs.filter (fun C => decide (2 ≤ C.length))).length
  have hXn : X.Nodup := projX_nodup R
  have hR_to_X : ∀ w ∈ R, w.1 ∈ X := fun w hw => mem_projX_iff.mpr ⟨w, hw, rfl⟩
  have hX_to_R : ∀ a ∈ X, ∃ w ∈ R, w.1 = a := fun _ ha => mem_projX_iff.mp ha
  have huR : u ∈ R := (hnotS u).mp huS
  have hvR : v ∈ R := (hnotS v).mp hvS
  have huX : u.1 ∈ X := hR_to_X u huR
  have hvX : v.1 ∈ X := hR_to_X v hvR
  obtain ⟨hne, hnd, hsub, hcon, hclo, hcov, hpw, hsum_len⟩ :=
    allComps_spec (simple_Hk k) hXn (HkBool_iff k)
  obtain ⟨Ce, hCe, huCe⟩ := hcov u.1 huX
  have hvCe : v.1 ∈ Ce := hclo Ce hCe u.1 huCe v.1 hvX huv
  have hCe_ge2 : 2 ≤ Ce.length := by
    have hnd2 : ([u.1, v.1] : List (KSub (Np k) k)).Nodup := by simp [huv.1]
    have hle := nodup_len_le_of_subset (ys := Ce) hnd2 (fun x hx => by
      simp at hx; rcases hx with rfl | rfl; exact huCe; exact hvCe)
    simpa using hle
  have hq1 : 1 ≤ q := List.length_pos_of_mem (List.mem_filter.mpr ⟨hCe, decide_eq_true hCe_ge2⟩)
  have hreach_from_uv : ∀ w ∈ liftComp R Ce,
      ReachIn (delEdgeG (Gk k) u v) R u w ∨ ReachIn (delEdgeG (Gk k) u v) R v w := by
    have haux : ∀ a b, ReachIn (Gk k) R a b → a = u →
        ReachIn (delEdgeG (Gk k) u v) R u b ∨ ReachIn (delEdgeG (Gk k) u v) R v b := by
      intro a b hrG; induction hrG with
      | refl _ => intro ha; subst ha; exact Or.inl (.refl huR)
      | @step b c _ he hc ih =>
        intro ha
        by_cases hde : (b = u ∧ c = v) ∨ (b = v ∧ c = u)
        · rcases hde with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (.refl hvR)
          · exact Or.inl (.refl huR)
        · rcases ih ha with hiu | hiv
          · exact Or.inl (.step hiu ⟨he, hde⟩ hc)
          · exact Or.inr (.step hiv ⟨he, hde⟩ hc)
    intro w hw
    exact haux u w (reachIn_lift_nonsing hX_to_R (hnd Ce hCe) hCe_ge2 (hsub Ce hCe) (hcon Ce hCe)
      (List.mem_filter.mpr ⟨huR, decide_eq_true huCe⟩) hw) rfl
  have hp'_le : p' ≤ 2 * cs.length - q + 1 := by
    obtain ⟨r, hr, hsep⟩ := ha'
    let reps := (List.finRange p').map r
    have hreps_nd : reps.Nodup := nodup_map_inj (List.nodup_finRange p') (fun i j hij =>
      Classical.byContradiction (fun hne' => hsep i j hne' (hij ▸ .refl (hr i))))
    have hreps_in_R : ∀ w ∈ reps, w ∈ R := fun w hw => by
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact (hnotS _).mp (hr i)
    have hreps_sep : ∀ w1 ∈ reps, ∀ w2 ∈ reps, w1 ≠ w2 → ¬ ReachIn (delEdgeG (Gk k) u v) R w1 w2 := by
      intro w1 h1 w2 h2 hne' hrIn
      rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
      exact hsep i j (fun eq => hne' (by rw [eq])) (ReachG.of_reachIn (fun w hw => (hnotS w).mpr hw) hrIn)
    have hper : ∀ C ∈ cs, (reps.filter (fun w => decide (w.1 ∈ C))).length ≤
        if C = Ce then 2 else if 2 ≤ C.length then 1 else 2 := by
      intro C hC
      by_cases hEqCe : C = Ce
      · subst hEqCe; simp only [↓reduceIte]
        apply Classical.byContradiction; intro hgt
        cases hf : reps.filter (fun w => decide (w.1 ∈ C)) with
        | nil => rw [hf] at hgt; simp at hgt
        | cons w1 r1 =>
          cases r1 with
          | nil => rw [hf] at hgt; simp at hgt
          | cons w2 r2 =>
            cases r2 with
            | nil => rw [hf] at hgt; simp at hgt
            | cons w3 _ =>
              have hndf := hreps_nd.filter (fun w => decide (w.1 ∈ C))
              rw [hf] at hndf
              have hm1 : w1 ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
              have hm2 : w2 ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
              have hm3 : w3 ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
              have h1 := hreach_from_uv w1 (List.mem_filter.mpr ⟨hreps_in_R _ (List.mem_filter.mp hm1).1, (List.mem_filter.mp hm1).2⟩)
              have h2 := hreach_from_uv w2 (List.mem_filter.mpr ⟨hreps_in_R _ (List.mem_filter.mp hm2).1, (List.mem_filter.mp hm2).2⟩)
              have h3 := hreach_from_uv w3 (List.mem_filter.mpr ⟨hreps_in_R _ (List.mem_filter.mp hm3).1, (List.mem_filter.mp hm3).2⟩)
              change (w1 :: w2 :: w3 :: _).Nodup at hndf
              simp only [List.nodup_cons, List.mem_cons, not_or] at hndf
              rcases h1 with a1 | a1 <;> rcases h2 with a2 | a2 <;> rcases h3 with a3 | a3
              · exact hreps_sep w1 (List.mem_filter.mp hm1).1 w2 (List.mem_filter.mp hm2).1 hndf.1.1 ((a1.rev hdelS).trans a2)
              · exact hreps_sep w1 (List.mem_filter.mp hm1).1 w2 (List.mem_filter.mp hm2).1 hndf.1.1 ((a1.rev hdelS).trans a2)
              · exact hreps_sep w1 (List.mem_filter.mp hm1).1 w3 (List.mem_filter.mp hm3).1 hndf.1.2.1 ((a1.rev hdelS).trans a3)
              · exact hreps_sep w2 (List.mem_filter.mp hm2).1 w3 (List.mem_filter.mp hm3).1 hndf.2.1.1 ((a2.rev hdelS).trans a3)
              · exact hreps_sep w2 (List.mem_filter.mp hm2).1 w3 (List.mem_filter.mp hm3).1 hndf.2.1.1 ((a2.rev hdelS).trans a3)
              · exact hreps_sep w1 (List.mem_filter.mp hm1).1 w3 (List.mem_filter.mp hm3).1 hndf.1.2.1 ((a1.rev hdelS).trans a3)
              · exact hreps_sep w1 (List.mem_filter.mp hm1).1 w2 (List.mem_filter.mp hm2).1 hndf.1.1 ((a1.rev hdelS).trans a2)
              · exact hreps_sep w1 (List.mem_filter.mp hm1).1 w2 (List.mem_filter.mp hm2).1 hndf.1.1 ((a1.rev hdelS).trans a2)
      · simp only [hEqCe, ↓reduceIte]
        have hdisjCe : ∀ x ∈ C, x ∉ Ce := by
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hC
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hCe
          by_cases hij : i.val < j.val
          · have hpw_ij := List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hij
            have hi' : cs[i.val]'i.isLt = C := hi
            have hj' : cs[j.val]'j.isLt = Ce := hj
            intro x hx1 hx2; exact hpw_ij x (by rw [hi']; exact hx1) (by rw [hj']; exact hx2)
          · have hgt : j.val < i.val := Classical.byContradiction (fun hge =>
              hEqCe (by rw [← hi, ← hj]; exact congrArg cs.get (Fin.ext (by omega))))
            have hpw_ji := List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt
            have hi' : cs[i.val]'i.isLt = C := hi
            have hj' : cs[j.val]'j.isLt = Ce := hj
            intro x hx1 hx2; exact hpw_ji x (by rw [hj']; exact hx2) (by rw [hi']; exact hx1)
        by_cases hC2 : 2 ≤ C.length
        · simp only [hC2, ↓reduceIte]
          apply Classical.byContradiction; intro hgt
          cases hf : reps.filter (fun w => decide (w.1 ∈ C)) with
          | nil => rw [hf] at hgt; simp at hgt
          | cons w1 r1 =>
            cases r1 with
            | nil => rw [hf] at hgt; simp at hgt
            | cons w2 _ =>
              have hndf := hreps_nd.filter (fun w => decide (w.1 ∈ C))
              rw [hf] at hndf
              change (w1 :: w2 :: _).Nodup at hndf
              rw [List.nodup_cons] at hndf
              have hm1 : w1 ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
              have hm2 : w2 ∈ reps.filter (fun w => decide (w.1 ∈ C)) := by rw [hf]; simp
              have hrG := reachIn_lift_nonsing hX_to_R (hnd C hC) hC2 (hsub C hC) (hcon C hC)
                (List.mem_filter.mpr ⟨hreps_in_R _ (List.mem_filter.mp hm1).1, (List.mem_filter.mp hm1).2⟩)
                (List.mem_filter.mpr ⟨hreps_in_R _ (List.mem_filter.mp hm2).1, (List.mem_filter.mp hm2).2⟩)
              have hrDel : ReachIn (delEdgeG (Gk k) u v) R w1 w2 := by
                have haux : ∀ a b, ReachIn (Gk k) R a b → a.1 ∈ C → ReachIn (delEdgeG (Gk k) u v) R a b := by
                  intro a b hr'; induction hr' with
                  | refl ha => intro _; exact .refl ha
                  | @step x y h1 he hy ih =>
                    intro haC
                    have hxC : x.1 ∈ C := by
                      clear ih he hy; induction h1 with
                      | refl _ => exact haC
                      | @step _ y' _ he' hy' ih' => exact hclo C hC _ ih' _ (hR_to_X y' hy') he'
                    have hne_e : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
                      rintro (⟨hxu, _⟩ | ⟨hxv, _⟩)
                      · exact hdisjCe u.1 (hxu ▸ hxC) huCe
                      · exact hdisjCe v.1 (hxv ▸ hxC) hvCe
                    exact .step (ih haC) ⟨he, hne_e⟩ hy
                exact haux w1 w2 hrG (decide_eq_true_eq.mp (List.mem_filter.mp hm1).2)
              exact hreps_sep w1 (List.mem_filter.mp hm1).1 w2 (List.mem_filter.mp hm2).1
                (fun eq => hndf.1 (by simp [eq])) hrDel
        · simp only [hC2, ↓reduceIte]
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C (hne C hC)
          have hpos := List.length_pos_of_mem ha
          exact filter_len_le_pair hreps_nd (by omega)
    have hcap := cov_sum_cap (fun C => if C = Ce then 2 else if 2 ≤ C.length then 1 else 2) cs reps
      hreps_nd (fun w hw => hcov w.1 (hR_to_X w (hreps_in_R w hw))) hper
    have hcs_nd : cs.Nodup := hpw.imp_of_mem (fun {C₁ C₂} hC₁ _ hdisj heq => by
      subst heq; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C₁ (hne C₁ hC₁); exact hdisj x hx hx)
    have haux : ∀ ds : List (List (KSub (Np k) k)), ds.Nodup →
        (ds.map (fun C => if C = Ce then 2 else if 2 ≤ C.length then 1 else 2)).sum +
        (ds.filter (fun C => decide (2 ≤ C.length))).length ≤
        2 * ds.length + (if Ce ∈ ds then 1 else 0) := by
      intro ds; induction ds with
      | nil => intro _; simp
      | cons C rest ih =>
        intro hdn; rw [List.nodup_cons] at hdn
        have hih := ih hdn.2
        by_cases h1 : C = Ce
        · subst h1; simp [hCe_ge2, hdn.1] at hih ⊢; omega
        · by_cases h2 : 2 ≤ C.length <;> by_cases hm : Ce ∈ rest <;> simp [h1, h2, hm] at hih ⊢ <;> omega
    have hsum := haux cs hcs_nd
    rw [ite_eq_left (show Ce ∈ cs from hCe)] at hsum
    have hplen : reps.length = p' := by simp [reps]
    rw [hplen] at hcap
    omega
  have hXne : X ≠ [] := List.ne_nil_of_mem huX
  obtain ⟨_, hck, _, hD_le⟩ := base_cut_bound hk hXn hXne
  change cs.length ≤ k at hck
  change Dp k cs.length ≤ np k - X.length at hD_le
  have hR_le_2X : R.length ≤ 2 * X.length := by
    have hle := nodup_len_le_of_subset (ys := X.flatMap (fun a => [(a, false), (a, true)])) hRn
      (fun w hw => List.mem_flatMap.mpr ⟨w.1, hR_to_X w hw, by rcases w with ⟨_, β⟩; cases β <;> simp⟩)
    rw [flatMap_pair_len] at hle; exact hle
  have hSge_2D : 2 * Dp k cs.length ≤ S.length := by
    have : 2 * (np k - X.length) ≤ S.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hD_le) this
  have hcs_nd : cs.Nodup := hpw.imp_of_mem (fun {C₁ C₂} hC₁ _ hdisj heq => by
    subst heq; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C₁ (hne C₁ hC₁); exact hdisj x hx hx)
  -- Rule out `c = 1`
  have hc_ne_1 : cs.length ≠ 1 := by
    intro hc1_eq
    have hp'2 : p' = 2 := by omega
    have hS_ge_2d1 : 2 * dp k - 1 ≤ S.length := by
      by_cases hR2 : R.length = 2
      · have : dp k ≤ np k - 1 := by unfold dp; omega
        omega
      · have hge2 : 2 ≤ R.length := by
          have hnd2 : ([u, v] : List (VtxG k)).Nodup := by
            simp [show u ≠ v from fun e => huv.1 (congrArg Prod.fst e)]
          have := nodup_len_le_of_subset (ys := R) hnd2 (fun w hw => by
            simp at hw; rcases hw with rfl | rfl; exact huR; exact hvR)
          simpa using this
        have hex_w : ∃ w ∈ R, w ≠ u ∧ w ≠ v := Classical.byContradiction (fun hno => by
          have hle := nodup_len_le_of_subset (ys := [u, v]) hRn (fun w hw => by
            simp; by_cases h1 : w = u
            · exact Or.inl h1
            · exact Or.inr (Classical.byContradiction (fun h2 => hno ⟨w, hw, h1, h2⟩)))
          simp at hle; omega)
        obtain ⟨w, hwR, hwu, hwv⟩ := hex_w
        have hwCe : w.1 ∈ Ce := by
          obtain ⟨C, hC, hwC⟩ := hcov w.1 (hR_to_X w hwR)
          cases hcl : cs with
          | nil => rw [hcl] at hc1_eq; simp at hc1_eq
          | cons C0 r0 =>
            cases r0 with
            | cons _ _ => rw [hcl] at hc1_eq; simp at hc1_eq
            | nil =>
              have h1 : C = C0 := by have : C ∈ cs := hC; rw [hcl] at this; simpa using this
              have h2 : Ce = C0 := by have : Ce ∈ cs := hCe; rw [hcl] at this; simpa using this
              rw [h1, ← h2] at hwC; exact hwC
        have hcut_from_side : ∀ z1 z2 : VtxG k,
            ((z1 = u ∧ z2 = v) ∨ (z1 = v ∧ z2 = u)) → w ≠ z1 → z2 ∈ R →
            ¬ ReachG (delEdgeG (Gk k) u v) S z1 z2 →
            ReachIn (delEdgeG (Gk k) u v) R z1 w → 2 * dp k ≤ (z1 :: S).length := by
          intro z1 z2 hpair hwz1 hz2R hsep_z hrz1w
          have hz1S : z1 ∉ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hz2S : z2 ∉ S := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hzn : (z1 :: S).Nodup := List.nodup_cons.mpr ⟨hz1S, hSn⟩
          have hw_not : w ∉ z1 :: S := by simp [hwz1, (hnotS w).mpr hwR]
          have hne12 : z2 ≠ z1 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact fun e => huv.1 (congrArg Prod.fst e.symm)
            · exact fun e => huv.1 (congrArg Prod.fst e)
          have hz2_not : z2 ∉ z1 :: S := by simp [hne12, hz2S]
          have hsep_Gk : ¬ ReachG (Gk k) (z1 :: S) w z2 := fun hrG => by
            have hrDel : ReachG (delEdgeG (Gk k) u v) S w z2 := by
              have haux : ∀ a b, ReachG (Gk k) (z1 :: S) a b → ReachG (delEdgeG (Gk k) u v) S a b := by
                intro a b hrG'; induction hrG' with
                | refl hm => exact .refl (fun h => hm (List.mem_cons_of_mem _ h))
                | @step b c h1 he hc ih =>
                  have hb_nz : b ≠ z1 := fun eq => h1.live.2 (by simp [eq])
                  have hc_nz : c ≠ z1 := fun eq => hc (by simp [eq])
                  have hne_e : ¬ ((b = u ∧ c = v) ∨ (b = v ∧ c = u)) := by
                    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hb_nz h; exact hc_nz h
                    · rintro (⟨_, h⟩ | ⟨h, _⟩); exact hc_nz h; exact hb_nz h
                  exact .step ih ⟨he, hne_e⟩ (fun h => hc (List.mem_cons_of_mem _ h))
              exact haux w z2 hrG
            exact hsep_z ((ReachG.of_reachIn (fun x hx => (hnotS x).mpr hx) hrz1w).trans hrDel)
          let R' := (allG k).filter (fun x => decide (x ∉ z1 :: S))
          let X' := projX R'
          have hR'n : R'.Nodup := (allG_nodup k).filter _
          have hX'n : X'.Nodup := projX_nodup R'
          have hS'len : (z1 :: S).length = 2 * np k - R'.length := by
            have h := allG_compl_len hzn hR'n (fun x => by simp [R', mem_allG]); omega
          have hX'ne : X' ≠ [] := List.ne_nil_of_mem (mem_projX_iff.mpr
            ⟨w, List.mem_filter.mpr ⟨mem_allG w, decide_eq_true hw_not⟩, rfl⟩)
          have hha' : AtLeastG (Gk k) (z1 :: S) 2 :=
            ⟨fun i => if i.val = 0 then w else z2,
             fun i => by by_cases hi : i.val = 0 <;> simp [hi, hw_not, hz2_not],
             fun i j hij hr => by
               by_cases hi : i.val = 0
               · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
                 simp only [hi, hj, ↓reduceIte] at hr; exact hsep_Gk hr
               · have hj : j.val = 0 := by omega
                 simp only [hi, hj, ↓reduceIte] at hr; exact hsep_Gk (hr.rev (simple_Gk k))⟩
          obtain ⟨_, hR'_le, hp'_2, _, _⟩ := projection_bound hha'
          obtain ⟨_, hck', _, hD_le'⟩ := base_cut_bound hk hX'n hX'ne
          change (allComps (HkBool k) X').length ≤ k at hck'
          change Dp k (allComps (HkBool k) X').length ≤ np k - X'.length at hD_le'
          change R'.length ≤ 2 * X'.length at hR'_le
          change 2 ≤ 2 * (allComps (HkBool k) X').length - ((allComps (HkBool k) X').filter (fun C => decide (2 ≤ C.length))).length at hp'_2
          by_cases hc'1 : (allComps (HkBool k) X').length = 1
          · have hR'le2 : R'.length ≤ 2 := Classical.byContradiction (fun hgt => by
              obtain ⟨_, _, _, _, _, _, _, hsum'⟩ := allComps_spec (simple_Hk k) hX'n (HkBool_iff k)
              have hX'ge2 : 2 ≤ X'.length := by omega
              have hq'1 : 1 ≤ ((allComps (HkBool k) X').filter (fun C => decide (2 ≤ C.length))).length := by
                cases hcl : allComps (HkBool k) X' with
                | nil => rw [hcl] at hc'1; simp at hc'1
                | cons C0 r0 =>
                  cases r0 with
                  | cons _ _ => rw [hcl] at hc'1; simp at hc'1
                  | nil =>
                    rw [hcl] at hsum'; simp at hsum'
                    have h2 : 2 ≤ C0.length := by omega
                    have hm : C0 ∈ ([C0] : List (List (KSub (Np k) k))).filter (fun C => decide (2 ≤ C.length)) :=
                      List.mem_filter.mpr ⟨by simp, decide_eq_true h2⟩
                    exact List.length_pos_of_mem hm
              omega)
            have : dp k ≤ np k - 1 := by unfold dp; omega
            omega
          · have hmono : ∀ a b, 2 ≤ a → a ≤ b → b ≤ k → Dp k a ≤ Dp k b := by
              intro a b ha hab hbk; induction hab with
              | refl => exact Nat.le_refl _
              | @step m hm ih =>
                have hstep : Dp k m ≤ Dp k (m + 1) := by
                  unfold Dp
                  have hm_pos : 2 ≤ m := Nat.le_trans ha hm
                  have hs1 : Np k - (m + 1 - 1) * k = Np k - (m - 1) * k - k := by
                    have : (m + 1 - 1) * k = (m - 1) * k + k := by
                      rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    omega
                  have hlo : k ≤ Np k - (m + 1 - 1) * k := by
                    have h1 : (m + 1 - 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
                    have h2 : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
                    rw [Nat.one_mul] at h2
                    have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
                    unfold Np; rw [Nat.mul_add, Nat.mul_one]; omega
                  rw [hs1]
                  have hpos : 1 ≤ choose (Np k - (m - 1) * k - k) (k - 1) := choose_pos (by omega)
                  have hch : choose (Np k - (m - 1) * k - k) k + 1 ≤ choose (Np k - (m - 1) * k) k := by
                    have hp : choose (Np k - (m - 1) * k - k + 1) k =
                        choose (Np k - (m - 1) * k - k) (k - 1) + choose (Np k - (m - 1) * k - k) k := by
                      cases k with | zero => omega | succ k' => simp [choose]
                    have hle : choose (Np k - (m - 1) * k - k + 1) k ≤ choose (Np k - (m - 1) * k) k :=
                      choose_le_choose_right k (by omega)
                    omega
                  omega
                exact Nat.le_trans (ih (by omega)) hstep
            have hD2 : Dp k 2 = dp k := by unfold Dp dp; simp; omega
            have hge : dp k ≤ Dp k (allComps (HkBool k) X').length := hD2 ▸ hmono 2 _ (by omega) (by omega) hck'
            omega
        rcases hreach_from_uv w (List.mem_filter.mpr ⟨hwR, decide_eq_true hwCe⟩) with hru | hrv
        · have := hcut_from_side u v (Or.inl ⟨rfl, rfl⟩) hwu hvR hsep_uv hru
          simp at this; omega
        · have := hcut_from_side v u (Or.inr ⟨rfl, rfl⟩) hwv huR (fun h => hsep_uv (h.rev hdelS)) hrv
          simp at this; omega
    have hbd := two_dp_sub_one_ge_two_T hk
    have hks := Nat.mul_le_mul_left k hS_ge_2d1
    rw [hp'2] at hltT; omega
  -- Rule out `2 ≤ c < k`
  have hc_eq_k : cs.length = k := Classical.byContradiction (fun hne_k => by
    have hD := D_ge_c_T hk (by omega : 2 ≤ cs.length) (by omega : cs.length ≤ k - 1)
    have hple : p' ≤ 2 * cs.length := by omega
    have : (np k - k) * p' ≤ k * S.length :=
      calc (np k - k) * p' ≤ (np k - k) * (2 * cs.length) := Nat.mul_le_mul_left _ hple
        _ = 2 * (cs.length * (np k - k)) := by ac_rfl
        _ ≤ 2 * (k * Dp k cs.length) := Nat.mul_le_mul_left 2 hD
        _ = k * (2 * Dp k cs.length) := by ac_rfl
        _ ≤ k * S.length := Nat.mul_le_mul_left k hSge_2D
    omega)
  -- Force `p' = 2k` and `q = 1`
  have hp'_eq_2k : p' = 2 * k := Classical.byContradiction (fun hne2k => by
    have hple : p' ≤ 2 * k - 1 := by omega
    have hDk := D_k_ge_half hk
    have hSge_k : 2 * Dp k k ≤ S.length := by have h := hSge_2D; rw [hc_eq_k] at h; exact h
    have : (np k - k) * p' ≤ k * S.length :=
      calc (np k - k) * p' ≤ (np k - k) * (2 * k - 1) := Nat.mul_le_mul_left _ hple
        _ = (2 * k - 1) * (np k - k) := Nat.mul_comm _ _
        _ ≤ 2 * k * Dp k k := hDk
        _ = k * (2 * Dp k k) := by ac_rfl
        _ ≤ k * S.length := Nat.mul_le_mul_left k hSge_k
    omega)
  have hq_eq_1 : q = 1 := by omega
  -- Support of `Ce` is at most `2k - 1`
  have hsupp_Ce_le : (suppOf Ce).length ≤ 2 * k - 1 := by
    have hsupps_pw : (cs.map suppOf).Pairwise (fun s₁ s₂ => ∀ x ∈ s₁, x ∉ s₂) := by
      rw [List.pairwise_map]
      refine hpw.imp_of_mem (fun {C₁ C₂} hC₁ hC₂ hdisj x hx1 hx2 => by
        rcases mem_suppOf_iff.mp hx1 with ⟨a, ha, hxa⟩
        rcases mem_suppOf_iff.mp hx2 with ⟨b, hb, hxb⟩
        exact hdisj b (hclo C₁ hC₁ a ha b (hsub C₂ hC₂ b hb) ⟨fun eq => hdisj a ha (eq ▸ hb), x, hxa, hxb⟩) hb)
    have hsum_supps : ((cs.map suppOf).map List.length).sum ≤ Np k := by
      have := sum_disjoint_lens_le (List.nodup_finRange (Np k)) (cs.map suppOf)
        (fun s hs => by rcases List.mem_map.mp hs with ⟨C, _, rfl⟩; exact suppOf_nodup C)
        (fun _ _ _ _ => List.mem_finRange _) hsupps_pw
      simpa [List.length_finRange] using this
    have haux : ∀ ds : List (List (KSub (Np k) k)), ds.Nodup → (∀ C ∈ ds, C ≠ []) →
        (if Ce ∈ ds then (suppOf Ce).length + (ds.length - 1) * k else ds.length * k) ≤
        ((ds.map suppOf).map List.length).sum := by
      intro ds; induction ds with
      | nil => intro _ _; simp
      | cons C rest ih =>
        intro hdn hdn_ne; rw [List.nodup_cons] at hdn
        have hih := ih hdn.2 (fun D hD => hdn_ne D (by simp [hD]))
        have hCk : k ≤ (suppOf C).length := suppOf_len_ge_k (hdn_ne C (by simp))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        by_cases h1 : C = Ce
        · subst h1; simp only [List.mem_cons, true_or, ↓reduceIte, hdn.1, Nat.add_sub_cancel] at hih ⊢; omega
        · by_cases h2 : Ce ∈ rest
          · have hne' : Ce ≠ C := fun e => h1 e.symm
            simp only [List.mem_cons, hne', h2, or_true, ↓reduceIte] at hih ⊢
            have : 1 ≤ rest.length := List.length_pos_of_mem h2
            have : rest.length * k = (rest.length - 1) * k + k := by
              have hsp := Nat.add_mul (rest.length - 1) 1 k
              rwa [show rest.length - 1 + 1 = rest.length by omega, Nat.one_mul] at hsp
            rw [Nat.add_sub_cancel]
            omega
          · have hne' : Ce ≠ C := fun e => h1 e.symm
            simp only [List.mem_cons, hne', h2, or_false, ↓reduceIte, Nat.succ_mul] at hih ⊢; omega
    have hge := haux cs hcs_nd hne
    rw [ite_eq_left (show Ce ∈ cs from hCe)] at hge
    have hN : (k - 1) * k + (2 * k - 1) = Np k := by
      unfold Np
      have : (k - 1) * k + 2 * k = k * (k + 1) := by
        rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega, Nat.mul_comm]
      omega
    rw [hc_eq_k] at hge
    omega
  -- Every two distinct blocks in `Ce` intersect
  have hCe_clique : ∀ a ∈ Ce, ∀ b ∈ Ce, a ≠ b → Hk k a b := fun a ha b hb hne_ab =>
    ⟨hne_ab, Classical.byContradiction (fun hdisj => by
      have hnd_app : (a.val ++ b.val).Nodup := List.nodup_append.mpr
        ⟨nodup_of_sorted a.property.2, nodup_of_sorted b.property.2,
         fun x hxa y hyb heq => hdisj ⟨x, hxa, heq ▸ hyb⟩⟩
      have hle := nodup_len_le_of_subset (ys := suppOf Ce) hnd_app (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact mem_suppOf_iff.mpr ⟨a, ha, h1⟩
        · exact mem_suppOf_iff.mpr ⟨b, hb, h2⟩)
      rw [List.length_append, a.property.1, b.property.1] at hle; omega)⟩
  -- Triangle kill
  have hCe_only_uv : ∀ a ∈ Ce, a = u.1 ∨ a = v.1 := fun a ha =>
    Classical.byContradiction (fun hno => by
      have hna : a ≠ u.1 := fun e => hno (Or.inl e)
      have hnb : a ≠ v.1 := fun e => hno (Or.inr e)
      obtain ⟨w, hwR, hwa⟩ := hX_to_R a (hsub Ce hCe a ha)
      have h1 : delEdgeG (Gk k) u v u w :=
        ⟨show Hk k u.1 w.1 by rw [hwa]; exact hCe_clique u.1 huCe a ha hna.symm,
         fun d => d.elim (fun z => hnb (by rw [← hwa, z.2])) (fun z => hna (by rw [← hwa, z.2]))⟩
      have h2 : delEdgeG (Gk k) u v w v :=
        ⟨show Hk k w.1 v.1 by rw [hwa]; exact hCe_clique a ha v.1 hvCe hnb,
         fun d => d.elim (fun z => hna (by rw [← hwa, z.1])) (fun z => hnb (by rw [← hwa, z.1]))⟩
      exact hsep_uv (.step (.step (.refl huS) h1 ((hnotS w).mpr hwR)) h2 hvS))
  -- 4-cycle kill
  have hlift_Ce_le_3 : (liftComp R Ce).length ≤ 3 := Classical.byContradiction (fun hgt => by
    have hsub4 : ∀ w ∈ liftComp R Ce, w ∈ [(u.1, false), (u.1, true), (v.1, false), (v.1, true)] := by
      intro w hw
      rcases hCe_only_uv w.1 (decide_eq_true_eq.mp (List.mem_filter.mp hw).2) with h | h <;>
        (rcases w with ⟨bw, βw⟩; simp at h; subst h; cases βw <;> simp)
    have hall4 : ∀ w ∈ [(u.1, false), (u.1, true), (v.1, false), (v.1, true)], w ∈ liftComp R Ce :=
      fun w hw => Classical.byContradiction (fun hwn => by
        have hle := nodup_len_le_of_subset (ys := [(u.1, false), (u.1, true), (v.1, false), (v.1, true)])
          (List.nodup_cons.mpr ⟨hwn, hRn.filter _⟩) (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hw
            · exact hsub4 x hx')
        simp at hle; omega)
    let u' : VtxG k := (u.1, !u.2)
    let v' : VtxG k := (v.1, !v.2)
    have hu'R : u' ∈ R := (List.mem_filter.mp (hall4 u' (by rcases u with ⟨bu, βu⟩; cases βu <;> simp [u']))).1
    have hv'R : v' ∈ R := (List.mem_filter.mp (hall4 v' (by rcases v with ⟨bv, βv⟩; cases βv <;> simp [v']))).1
    have h1 : delEdgeG (Gk k) u v u v' :=
      ⟨huv, fun d => d.elim (fun z => by have := congrArg Prod.snd z.2; cases v.2 <;> simp [v'] at this)
        (fun z => huv.1 (congrArg Prod.fst z.1))⟩
    have h2 : delEdgeG (Gk k) u v v' u' :=
      ⟨(simple_Hk k).2 _ _ huv, fun d => d.elim (fun z => huv.1 (congrArg Prod.fst z.1).symm)
        (fun z => by have := congrArg Prod.snd z.1; rcases v with ⟨_, βv⟩; cases βv <;> simp [v'] at this)⟩
    have h3 : delEdgeG (Gk k) u v u' v :=
      ⟨huv, fun d => d.elim (fun z => by have := congrArg Prod.snd z.1; rcases u with ⟨_, βu⟩; cases βu <;> simp [u'] at this)
        (fun z => huv.1 (congrArg Prod.fst z.2.symm))⟩
    exact hsep_uv (.step (.step (.step (.refl huS) h1 ((hnotS v').mpr hv'R)) h2 ((hnotS u').mpr hu'R)) h3 hvS))
  -- Total surviving vertices `|R| ≤ 3 + 2 * (k - 1) = 2k + 1`
  have hR_le_2k1 : R.length ≤ 2 * k + 1 := by
    have htot := cov_sum_cap (fun C => if C = Ce then 3 else 2) cs R hRn
      (fun w hw => hcov w.1 (hR_to_X w hw))
      (fun C hC => by
        by_cases h1 : C = Ce
        · subst h1; simpa [liftComp] using hlift_Ce_le_3
        · simp only [h1, ↓reduceIte]
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C (hne C hC)
          have hpos := List.length_pos_of_mem ha
          have hC1 : C.length = 1 := Classical.byContradiction (fun hne1 => by
            have h2 : 2 ≤ C.length := by omega
            have hnd2 : ([C, Ce] : List (List (KSub (Np k) k))).Nodup := by simp [h1]
            have hle := nodup_len_le_of_subset (ys := cs.filter (fun D => decide (2 ≤ D.length))) hnd2
              (fun D hD => by
                simp at hD; rcases hD with rfl | rfl
                · exact List.mem_filter.mpr ⟨hC, decide_eq_true h2⟩
                · exact List.mem_filter.mpr ⟨hCe, decide_eq_true hCe_ge2⟩)
            simp at hle; omega)
          exact filter_len_le_pair hRn hC1)
    have haux : ∀ ds : List (List (KSub (Np k) k)), ds.Nodup →
        (ds.map (fun C => if C = Ce then 3 else 2)).sum ≤ 2 * ds.length + (if Ce ∈ ds then 1 else 0) := by
      intro ds; induction ds with
      | nil => intro _; simp
      | cons C rest ih =>
        intro hdn; rw [List.nodup_cons] at hdn
        have hih := ih hdn.2
        by_cases h1 : C = Ce
        · subst h1; simp [hdn.1] at hih ⊢; omega
        · by_cases hm : Ce ∈ rest <;> simp [h1, hm] at hih ⊢ <;> omega
    have h2 := haux cs hcs_nd
    rw [ite_eq_left (show Ce ∈ cs from hCe)] at h2
    omega
  have hSge : 2 * (np k - k) - 1 ≤ S.length := by
    have := np_ge_10 hk; omega
  rw [hp'_eq_2k] at hstrict
  have : (2 * (np k - k) - 1) * (2 * k) ≤ 2 * k * S.length := by
    rw [Nat.mul_comm _ (2 * k)]; exact Nat.mul_le_mul_left (2 * k) hSge
  omega

theorem exact_edge_drop_Gk {k : Nat} (hk : 2 ≤ k) {u v : VtxG k} (huv : Gk k u v) :
    ToughG (delEdgeG (Gk k) u v) (2 * (np k - k) - 1) (2 * k) ∧
    AttainedG (delEdgeG (Gk k) u v) (2 * (np k - k) - 1) (2 * k) := by
  refine ⟨edge_drop_Gk_lower hk huv, ?_⟩
  obtain ⟨S, hSn, hSlen, ha⟩ := edge_drop_Gk_upper hk huv
  exact ⟨S, hSn, 2 * k, by omega, ha, by rw [hSlen, Nat.mul_comm]⟩

theorem minimally_tough_Gk {k : Nat} (hk : 2 ≤ k) :
    MinimallyToughG (Gk k) (np k - k) k := by
  refine ⟨noncomplete_Gk hk, tough_Gk hk, attained_Gk hk, ?_⟩
  intro u v huv ht
  obtain ⟨S, hSn, hSlen, ha⟩ := edge_drop_Gk_upper hk huv
  have hbd := ht S hSn (2 * k) (by omega) ha
  rw [hSlen] at hbd
  have hmul : (np k - k) * (2 * k) = k * (2 * (np k - k)) := by ac_rfl
  have hlt : k * (2 * (np k - k) - 1) < k * (2 * (np k - k)) :=
    Nat.mul_lt_mul_of_pos_left (by have := tau_gt_one hk; omega) (by omega)
  omega

/-! ## Transport `G_k` to `Fin (2 * np k)` and prove Hasanvand's Conjecture 4.1 -/

def encG (k : Nat) (i : Fin (2 * np k)) : VtxG k :=
  (allG k).get (i.cast (allG_length k).symm)

noncomputable def decG (k : Nat) (u : VtxG k) : Fin (2 * np k) :=
  (Classical.choose (List.mem_iff_get.mp (mem_allG u))).cast (allG_length k)

theorem encG_decG (k : Nat) (u : VtxG k) : encG k (decG k u) = u :=
  Classical.choose_spec (List.mem_iff_get.mp (mem_allG u))

theorem decG_encG (k : Nat) (i : Fin (2 * np k)) : decG k (encG k i) = i := by
  have h := encG_decG k (encG k i)
  have hget := nodup_get_eq (allG_nodup k) h
  exact Fin.ext (by have := congrArg Fin.val hget; simpa [encG] using this)

def GkFin (k : Nat) : Rel (2 * np k) :=
  fun u v => Gk k (encG k u) (encG k v)

theorem GkFin_properties {k : Nat} (hk : 2 ≤ k) :
    Simple (GkFin k) ∧ Connected (GkFin k) ∧ Noncomplete (GkFin k) ∧
    Regular (GkFin k) (2 * dp k) ∧ VertexTransitive (GkFin k) ∧
    MinimallyTough (GkFin k) (np k - k) k :=
  ⟨transport_simple (G := Gk k) (e := encG k) (simple_Gk k),
   transport_connected (G := Gk k) (e := encG k) (inv := decG k) (encG_decG k) (decG_encG k) (connected_Gk hk),
   transport_noncomplete (G := Gk k) (e := encG k) (inv := decG k) (encG_decG k) (noncomplete_Gk hk),
   transport_regular (G := Gk k) (e := encG k) (inv := decG k) (encG_decG k) (decG_encG k) (allG_nodup k) mem_allG (deg_Gk hk),
   transport_vt (G := Gk k) (e := encG k) (inv := decG k) (encG_decG k) (decG_encG k) (vertex_transitive_Gk k),
   transport_minTough (G := Gk k) (e := encG k) (inv := decG k) (encG_decG k) (decG_encG k) (minimally_tough_Gk hk)⟩

/-- Main theorem (Hasanvand's Conjecture 4.1, `arXiv:2505.08131`, p. 10). -/
theorem hasanvand_conjecture_4_1 :
    ∀ C : Nat, ∃ (n : Nat) (G : Rel n) (p q d : Nat),
      Simple G ∧ Connected G ∧ Noncomplete G ∧ Regular G d ∧ VertexTransitive G ∧
      MinimallyTough G p q ∧ 0 < q ∧ q < p ∧ C * p + q < q * d := by
  intro C
  let k := C + 2
  have hk : 2 ≤ k := by omega
  obtain ⟨hs, hc, hn, hr, hvt, hmt⟩ := GkFin_properties hk
  exact ⟨2 * np k, GkFin k, np k - k, k, 2 * dp k, hs, hc, hn, hr, hvt, hmt,
    by omega, tau_gt_one hk, hasanvand_arith C⟩

end Hasanvand
