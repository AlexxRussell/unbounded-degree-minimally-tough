module
public import Std

/-! Self-contained binomial coefficients, `sublistsLen`, convexity transfer bound,
    and all exact `Nat` inequalities from Sections 1, 2, 4, 5, and 6 of the proof. -/
@[expose] public section
namespace Hasanvand

/-! ## Self-contained `fact`, `choose`, `descFact`, and `sublistsLen` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (by omega) (fact_pos n)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp [choose, choose_self n, choose_eq_zero_of_lt (by omega : n < n + 1)]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp [choose, choose_zero_right, choose_one_right n]; omega

theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | _, 0, _ => by rw [choose_zero_right]; omega
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have := choose_pos (n := n) (k := k) (by omega)
    omega

theorem choose_le_choose_right (k : Nat) : ∀ {a b : Nat}, a ≤ b → choose a k ≤ choose b k := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose_zero_right]
    | succ k' =>
      simp only [choose]
      omega

def descFact : Nat → Nat → Nat
  | _, 0 => 1
  | m, t + 1 => (m - t) * descFact m t

theorem descFact_eq_choose_mul_fact : ∀ (k n : Nat), descFact n k = choose n k * fact k
  | 0, n => by simp [descFact, fact, choose_zero_right]
  | k + 1, 0 => by simp [descFact, choose]
  | k + 1, n + 1 => by
    -- Prove via `descFact (n + 1) (k + 1) = (n + 1) * descFact n k`!
    have hshift : ∀ t m : Nat, descFact (m + 1) (t + 1) = (m + 1) * descFact m t := by
      intro t m
      induction t with
      | zero => simp [descFact]
      | succ t ih =>
        rw [descFact, ih]
        have hstep : descFact (m + 1) (t + 1) = (m + 1) * descFact m t := ih
        have hlast : m + 1 - (t + 1) = m - t := by omega
        rw [hlast]
        change (m - t) * ((m + 1) * descFact m t) = (m + 1) * ((m - t) * descFact m t)
        ac_rfl
    have hpas : ∀ t m : Nat, descFact (m + 1) (t + 1) = (t + 1) * descFact m t + descFact m (t + 1) := by
      intro t m
      rw [hshift]
      have htail : descFact m (t + 1) = (m - t) * descFact m t := rfl
      rw [htail]
      by_cases ht : t ≤ m
      · rw [← Nat.add_mul]; congr 1; omega
      · have hzero : descFact m t = 0 := by
          have hz : ∀ j s : Nat, s < j → descFact s j = 0 := by
            intro j
            induction j with
            | zero => intro s h; omega
            | succ j ihj =>
              intro s h
              by_cases hs : s = j
              · subst hs; simp [descFact]
              · rw [descFact, ihj s (by omega), Nat.mul_zero]
          exact hz t m (by omega)
        simp [hzero]
    rw [hpas, descFact_eq_choose_mul_fact k n, descFact_eq_choose_mul_fact (k + 1) n]
    simp only [choose, fact, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    ac_rfl

theorem choose_succ_right_eq (n k : Nat) :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  have h1 := descFact_eq_choose_mul_fact (k + 1) n
  have h2 := descFact_eq_choose_mul_fact k n
  rw [descFact, h2] at h1
  simp only [fact] at h1
  have h3 : (choose n (k + 1) * (k + 1)) * fact k = (choose n k * (n - k)) * fact k := by
    calc (choose n (k + 1) * (k + 1)) * fact k
        = choose n (k + 1) * ((k + 1) * fact k) := by ac_rfl
      _ = (n - k) * (choose n k * fact k) := h1.symm
      _ = (choose n k * (n - k)) * fact k := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (fact_pos k) h3

def sublistsLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: s => sublistsLen (k + 1) s ++ (sublistsLen k s).map (a :: ·)

theorem sublistsLen_length {α : Type} :
    ∀ (k : Nat) (s : List α), (sublistsLen k s).length = choose s.length k
  | 0, s => by simp [sublistsLen, choose_zero_right]
  | k + 1, [] => by simp [sublistsLen, choose]
  | k + 1, a :: s => by
    simp only [sublistsLen, List.length_append, List.length_map, List.length_cons, choose]
    rw [sublistsLen_length (k + 1) s, sublistsLen_length k s, Nat.add_comm]

theorem mem_sublistsLen_length {α : Type} :
    ∀ {k : Nat} {s l : List α}, l ∈ sublistsLen k s → l.length = k
  | 0, _, l, h => by simp [sublistsLen] at h; simp [h]
  | k + 1, [], _, h => by simp [sublistsLen] at h
  | k + 1, _ :: s, l, h => by
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨l', hl', rfl⟩
    · exact mem_sublistsLen_length h1
    · simp [mem_sublistsLen_length hl']

theorem mem_sublistsLen_sub {α : Type} :
    ∀ {k : Nat} {s l : List α}, l ∈ sublistsLen k s → ∀ x ∈ l, x ∈ s
  | 0, _, l, h, _, hx => by simp [sublistsLen] at h; subst h; simp at hx
  | k + 1, [], _, h, _, _ => by simp [sublistsLen] at h
  | k + 1, a :: s, l, h, x, hx => by
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨l', hl', rfl⟩
    · exact List.mem_cons_of_mem _ (mem_sublistsLen_sub h1 x hx)
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact .head _
      · exact List.mem_cons_of_mem _ (mem_sublistsLen_sub hl' x hx')

theorem mem_sublistsLen_pairwise {α : Type} {R : α → α → Prop} :
    ∀ {k : Nat} {s l : List α}, s.Pairwise R → l ∈ sublistsLen k s → l.Pairwise R
  | 0, _, l, _, h => by simp [sublistsLen] at h; subst h; exact .nil
  | k + 1, [], _, _, h => by simp [sublistsLen] at h
  | k + 1, a :: s, l, hp, h => by
    rw [List.pairwise_cons] at hp
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨l', hl', rfl⟩
    · exact mem_sublistsLen_pairwise hp.2 h1
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => hp.1 x (mem_sublistsLen_sub hl' x hx),
        mem_sublistsLen_pairwise hp.2 hl'⟩

theorem sublistsLen_nodup {α : Type} :
    ∀ {k : Nat} {s : List α}, s.Nodup → (sublistsLen k s).Nodup
  | 0, _, _ => by simp [sublistsLen]
  | k + 1, [], _ => by simp [sublistsLen]
  | k + 1, a :: s, hn => by
    rw [List.nodup_cons] at hn
    simp only [sublistsLen, List.nodup_append]
    refine ⟨sublistsLen_nodup hn.2, ?_, ?_⟩
    · exact List.pairwise_map.mpr ((sublistsLen_nodup hn.2).imp (fun h heq => h (List.cons.inj heq).2))
    · intro l1 hl1 l2 hl2 heq
      rcases List.mem_map.mp hl2 with ⟨l', _, rfl⟩
      subst heq
      exact hn.1 (mem_sublistsLen_sub hl1 a (by simp))

theorem mem_sublistsLen_of_sorted {N : Nat} :
    ∀ {k : Nat} {s l : List (Fin N)},
      s.Pairwise (· < ·) → l.Pairwise (· < ·) → l.length = k →
      (∀ x ∈ l, x ∈ s) → l ∈ sublistsLen k s
  | 0, _, l, _, _, hlen, _ => by
    cases l with
    | nil => simp [sublistsLen]
    | cons _ _ => simp at hlen
  | k + 1, [], l, _, _, hlen, hsub => by
    cases l with
    | nil => simp at hlen
    | cons a _ => exact False.elim (by simpa using hsub a (by simp))
  | k + 1, a :: s, l, hs, hl, hlen, hsub => by
    rw [List.pairwise_cons] at hs
    cases l with
    | nil => simp at hlen
    | cons b t =>
      rw [List.pairwise_cons] at hl
      have hb : b ∈ a :: s := hsub b (by simp)
      rcases List.mem_cons.mp hb with rfl | hbs
      · have htsub : ∀ x ∈ t, x ∈ s := by
          intro x hx
          have hxm := hsub x (by simp [hx])
          rcases List.mem_cons.mp hxm with rfl | hxs
          · exact False.elim (Nat.lt_irrefl _ (hl.1 _ hx))
          · exact hxs
        have htmem := mem_sublistsLen_of_sorted hs.2 hl.2 (by simpa using hlen) htsub
        simp only [sublistsLen, List.mem_append, List.mem_map]
        exact Or.inr ⟨t, htmem, rfl⟩
      · have hgt : a < b := hs.1 b hbs
        have hlsub : ∀ x ∈ b :: t, x ∈ s := by
          intro x hx
          have hxm := hsub x hx
          rcases List.mem_cons.mp hxm with rfl | hxs
          · rcases List.mem_cons.mp hx with hba | hxt
            · exact False.elim (Nat.lt_irrefl _ (hba ▸ hgt))
            · exact False.elim (Nat.lt_asymm hgt (hl.1 _ hxt))
          · exact hxs
        have hmem := mem_sublistsLen_of_sorted hs.2 (List.pairwise_cons.mpr hl) hlen hlsub
        simp only [sublistsLen, List.mem_append]
        exact Or.inl hmem

/-! ## Parameters for the doubled Kneser-complement family -/

def Np (k : Nat) : Nat := k * (k + 1) - 1
def np (k : Nat) : Nat := choose (Np k) k
def Bp (k : Nat) : Nat := choose (2 * k - 1) k
def dp (k : Nat) : Nat := np k - 1 - choose (Np k - k) k
def Dp (k c : Nat) : Nat := np k - choose (Np k - (c - 1) * k) k - (c - 1)

/-! ## `k`-subsets of `Fin N` as strictly increasing lists -/

abbrev KSub (N k : Nat) := { l : List (Fin N) // l.length = k ∧ l.Pairwise (· < ·) }

def memSub {N k : Nat} (a : KSub N k) (x : Fin N) : Prop := x ∈ a.val

instance {N k : Nat} : DecidableEq (KSub N k) := fun a b =>
  if h : a.val = b.val then isTrue (Subtype.ext h)
  else isFalse (fun heq => h (congrArg Subtype.val heq))

def toKSubList {N k : Nat} (s : List (Fin N)) (hs : s.Pairwise (· < ·)) : List (KSub N k) :=
  (sublistsLen k s).pmap (fun l (h : l.length = k ∧ l.Pairwise (· < ·)) => (⟨l, h⟩ : KSub N k))
    (fun _ hl => ⟨mem_sublistsLen_length hl, mem_sublistsLen_pairwise hs hl⟩)

theorem toKSubList_length {N k : Nat} (s : List (Fin N)) (hs : s.Pairwise (· < ·)) :
    (toKSubList (k := k) s hs).length = choose s.length k := by
  simp [toKSubList, sublistsLen_length]

theorem toKSubList_nodup {N k : Nat} (s : List (Fin N)) (hs : s.Pairwise (· < ·)) :
    (toKSubList (k := k) s hs).Nodup := by
  have hsn : s.Nodup := hs.imp (fun h => Fin.ne_of_lt h)
  have haux : ∀ (l : List (List (Fin N))) (hp : ∀ a ∈ l, a.length = k ∧ a.Pairwise (· < ·)),
      l.Nodup → (l.pmap (fun a h => (⟨a, h⟩ : KSub N k)) hp).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact .nil
    | cons a rest ih =>
      intro hp hn
      rw [List.nodup_cons] at hn
      rw [List.pmap_cons, List.nodup_cons]
      refine ⟨?_, ih _ hn.2⟩
      intro hm
      rcases List.mem_pmap.mp hm with ⟨b, hb, heq⟩
      have hba : b = a := congrArg Subtype.val heq
      exact hn.1 (hba ▸ hb)
  exact haux _ _ (sublistsLen_nodup hsn)

theorem mem_toKSubList_iff {N k : Nat} (s : List (Fin N)) (hs : s.Pairwise (· < ·))
    (a : KSub N k) : a ∈ toKSubList s hs ↔ ∀ x ∈ a.val, x ∈ s := by
  unfold toKSubList
  constructor
  · intro h
    rcases List.mem_pmap.mp h with ⟨l, hl, heq⟩
    have : a.val = l := congrArg Subtype.val heq.symm
    rw [this]
    exact mem_sublistsLen_sub hl
  · intro hsub
    refine List.mem_pmap.mpr ⟨a.val, ?_, rfl⟩
    exact mem_sublistsLen_of_sorted hs a.property.2 a.property.1 hsub

theorem finRange_pairwise_lt (N : Nat) : (List.finRange N).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

def allKSub (N k : Nat) : List (KSub N k) :=
  toKSubList (List.finRange N) (finRange_pairwise_lt N)

theorem allKSub_length (N k : Nat) : (allKSub N k).length = choose N k := by
  simp [allKSub, toKSubList_length]

theorem allKSub_nodup (N k : Nat) : (allKSub N k).Nodup :=
  toKSubList_nodup _ _

theorem mem_allKSub {N k : Nat} (a : KSub N k) : a ∈ allKSub N k :=
  (mem_toKSubList_iff _ _ a).mpr (fun x _ => List.mem_finRange x)

private theorem len_le_of_nodup_sub {α : Type} [DecidableEq α] {xs ys : List α}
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

theorem card_supported_le {N k : Nat} {xs : List (KSub N k)} {s : List (Fin N)}
    (hxn : xs.Nodup) (_hsn : s.Nodup)
    (hsub : ∀ a ∈ xs, ∀ x ∈ a.val, x ∈ s) :
    xs.length ≤ choose s.length k := by
  let s' := (List.finRange N).filter (fun x => decide (x ∈ s))
  have hs'p : s'.Pairwise (· < ·) := (finRange_pairwise_lt N).filter _
  have hle : xs.length ≤ (toKSubList (k := k) s' hs'p).length := by
    apply len_le_of_nodup_sub hxn
    intro a ha
    refine (mem_toKSubList_iff s' hs'p a).mpr (fun x hx => ?_)
    exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hsub a ha x hx]⟩
  have hlen_le : s'.length ≤ s.length :=
    len_le_of_nodup_sub (((finRange_pairwise_lt N).filter _).imp (fun h => Fin.ne_of_lt h))
      (fun x hx => by simpa [s'] using (List.mem_filter.mp hx).2)
  rw [toKSubList_length] at hle
  exact Nat.le_trans hle (choose_le_choose_right k hlen_le)

/-! ## Exact convexity transfer bound (Section 1) -/

theorem choose_transfer {k x y : Nat} (hk : 1 ≤ k) (hxy : y ≤ x) (hy : k < y) :
    choose x k + choose y k ≤ choose (x + 1) k + choose (y - 1) k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases y with
    | zero => omega
    | succ y' =>
      have h1 : choose (x + 1) (k' + 1) = choose x k' + choose x (k' + 1) := rfl
      have h2 : choose (y' + 1) (k' + 1) = choose y' k' + choose y' (k' + 1) := rfl
      have hmono : choose y' k' ≤ choose x k' := choose_le_choose_right k' (by omega)
      simp only [Nat.add_sub_cancel]
      omega

theorem sum_choose_pair_le {k a b : Nat} (hk : 1 ≤ k) (ha : k ≤ a) (hb : k ≤ b) :
    choose a k + choose b k ≤ choose (a + b - k) k + 1 := by
  suffices h : ∀ d a b, k ≤ a → k ≤ b → min a b - k = d →
      choose a k + choose b k ≤ choose (a + b - k) k + 1 by
    exact h (min a b - k) a b ha hb rfl
  intro d
  induction d with
  | zero =>
    intro a b ha hb hmin
    have hcase : a = k ∨ b = k := by omega
    rcases hcase with rfl | rfl
    · have : a + b - a = b := by omega
      rw [this, choose_self]; omega
    · have : a + b - b = a := by omega
      rw [this, choose_self]; omega
  | succ d ih =>
    intro a b ha hb hmin
    by_cases hab : b ≤ a
    · have htr := choose_transfer hk hab (by omega : k < b)
      have hstep := ih (a + 1) (b - 1) (by omega) (by omega) (by omega)
      have heq : a + 1 + (b - 1) - k = a + b - k := by omega
      rw [heq] at hstep
      omega
    · have hba : a ≤ b := by omega
      have htr := choose_transfer hk hba (by omega : k < a)
      have hstep := ih (b + 1) (a - 1) (by omega) (by omega) (by omega)
      have heq : b + 1 + (a - 1) - k = a + b - k := by omega
      rw [heq] at hstep
      omega

theorem sum_choose_le_of_sum_le {k M : Nat} (hk : 1 ≤ k) :
    ∀ (sizes : List Nat), 1 ≤ sizes.length → (∀ s ∈ sizes, k ≤ s) → sizes.sum ≤ M →
      (sizes.map (fun s => choose s k)).sum ≤
        choose (M - (sizes.length - 1) * k) k + (sizes.length - 1)
  | [], hlen, _, _ => by simp at hlen
  | [s], _, _, hsum => by
    simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_mul,
      Nat.sub_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact choose_le_choose_right k (by simpa using hsum)
  | a :: b :: rest, _, hge, hsum => by
    have ha : k ≤ a := hge a (by simp)
    have hb : k ≤ b := hge b (by simp)
    have hrest : ∀ s ∈ rest, k ≤ s := fun s hs => hge s (by simp [hs])
    have hlen_rec : 1 ≤ ((a + b - k) :: rest).length := by simp
    have hge_rec : ∀ s ∈ ((a + b - k) :: rest), k ≤ s := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · omega
      · exact hrest s hs'
    have hsum_rec : ((a + b - k) :: rest).sum ≤ M - k := by
      simp only [List.sum_cons] at hsum ⊢
      omega
    have ih := sum_choose_le_of_sum_le (k := k) (M := M - k) hk ((a + b - k) :: rest)
      hlen_rec hge_rec hsum_rec
    have hpair := sum_choose_pair_le hk ha hb
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have heq : M - k - (rest.length + 1 - 1) * k = M - (rest.length + 1 + 1 - 1) * k := by
      have h1 : (rest.length + 1 + 1 - 1) * k = k + (rest.length + 1 - 1) * k := by
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
        omega
      omega
    rw [heq] at ih
    omega

/-! ## Descending-factorial ratio inequalities -/

theorem descFact_ratio {p q : Nat} :
    ∀ (t m r : Nat), p * r ≤ q * m → r ≤ m → t ≤ r →
      p ^ t * descFact r t ≤ q ^ t * descFact m t
  | 0, _, _, _, _, _ => by simp [descFact]
  | t + 1, m, r, hpq, hrm, htr => by
    have ih := descFact_ratio t m r hpq hrm (by omega)
    have hstep : p * (r - t) ≤ q * (m - t) := by
      have h1 : p * (r - t) * r ≤ q * (m - t) * r := by
        calc p * (r - t) * r
            = (p * r) * (r - t) := by ac_rfl
          _ ≤ (q * m) * (r - t) := Nat.mul_le_mul_right _ hpq
          _ ≤ (q * (m - t)) * r := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
            apply Nat.mul_le_mul_left q
            have hr_eq : m * (r - t) + m * t = m * r := by rw [← Nat.mul_add]; congr 1; omega
            have hm_eq : (m - t) * r + t * r = m * r := by rw [← Nat.add_mul]; congr 1; omega
            have htr_le : t * r ≤ m * t := by rw [Nat.mul_comm t r]; exact Nat.mul_le_mul_right t hrm
            omega
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    simp only [descFact, Nat.pow_succ]
    calc (p ^ t * p) * ((r - t) * descFact r t)
        = (p * (r - t)) * (p ^ t * descFact r t) := by ac_rfl
      _ ≤ (q * (m - t)) * (q ^ t * descFact m t) := Nat.mul_le_mul hstep ih
      _ = (q ^ t * q) * ((m - t) * descFact m t) := by ac_rfl

theorem descFact_ratio_lt {p q : Nat} (hpq_le : p ≤ q) :
    ∀ (t m r : Nat), q * m < p * r → 1 ≤ t → t ≤ m →
      q ^ t * descFact m t < p ^ t * descFact r t
  | 0, _, _, _, ht, _ => by omega
  | 1, m, r, hlt, _, _ => by simpa [descFact] using hlt
  | t + 2, m, r, hlt, _, htm => by
    have ih := descFact_ratio_lt hpq_le (t + 1) m r hlt (by omega) (by omega)
    have hstep : q * (m - (t + 1)) < p * (r - (t + 1)) := by
      have hp_pos : 0 < p := by cases p with | zero => simp at hlt | succ _ => omega
      have hmr : m ≤ r :=
        Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m hpq_le) hlt))
      have hqm : q * (m - (t + 1)) + q * (t + 1) = q * m := by
        rw [← Nat.mul_add]; congr 1; omega
      have hpr : p * (r - (t + 1)) + p * (t + 1) = p * r := by
        rw [← Nat.mul_add]; congr 1; omega
      have hp_t : p * (t + 1) ≤ q * (t + 1) := Nat.mul_le_mul_right _ hpq_le
      have hdiff_lt : q * (m - (t + 1)) + p * (t + 1) < p * (r - (t + 1)) + p * (t + 1) := by
        calc q * (m - (t + 1)) + p * (t + 1)
            ≤ q * (m - (t + 1)) + q * (t + 1) := Nat.add_le_add_left hp_t _
          _ = q * m := hqm
          _ < p * r := hlt
          _ = p * (r - (t + 1)) + p * (t + 1) := hpr.symm
      exact Nat.lt_of_add_lt_add_right hdiff_lt
    have hpos_r : 0 < p ^ (t + 1) * descFact r (t + 1) := by
      have hp_pos : 0 < p := by cases p with | zero => simp at hlt | succ _ => omega
      have hmr : m ≤ r := by
        have h1 : p * m ≤ q * m := Nat.mul_le_mul_right m hpq_le
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 hlt))
      have hpow_pos : ∀ j : Nat, 0 < p ^ j := by
        intro j; induction j with
        | zero => simp
        | succ _ ihj => exact Nat.mul_pos ihj hp_pos
      have h2 : 0 < descFact r (t + 1) := by
        rw [descFact_eq_choose_mul_fact]
        exact Nat.mul_pos (choose_pos (by omega)) (fact_pos _)
      exact Nat.mul_pos (hpow_pos (t + 1)) h2
    simp only [descFact, Nat.pow_succ]
    calc (q ^ (t + 1) * q) * ((m - (t + 1)) * descFact m (t + 1))
        = (q * (m - (t + 1))) * (q ^ (t + 1) * descFact m (t + 1)) := by ac_rfl
      _ ≤ (q * (m - (t + 1))) * (p ^ (t + 1) * descFact r (t + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt ih)
      _ < (p * (r - (t + 1))) * (p ^ (t + 1) * descFact r (t + 1)) :=
          Nat.mul_lt_mul_of_pos_right hstep hpos_r
      _ = (p ^ (t + 1) * p) * ((r - (t + 1)) * descFact r (t + 1)) := by ac_rfl

theorem choose_ratio_le {p q k m r : Nat}
    (hpq : p * r ≤ q * m) (hrm : r ≤ m) (hkr : k ≤ r) :
    p ^ k * choose r k ≤ q ^ k * choose m k := by
  have hd := descFact_ratio k m r hpq hrm hkr
  rw [descFact_eq_choose_mul_fact, descFact_eq_choose_mul_fact] at hd
  have h3 : (p ^ k * choose r k) * fact k ≤ (q ^ k * choose m k) * fact k := by
    calc (p ^ k * choose r k) * fact k = p ^ k * (choose r k * fact k) := by ac_rfl
      _ ≤ q ^ k * (choose m k * fact k) := hd
      _ = (q ^ k * choose m k) * fact k := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h3 (fact_pos k)

theorem choose_ratio_lt {p q k m r : Nat}
    (hpq_le : p ≤ q) (hlt : q * m < p * r) (hk : 1 ≤ k) (hkm : k ≤ m) :
    q ^ k * choose m k < p ^ k * choose r k := by
  have hd := descFact_ratio_lt hpq_le k m r hlt hk hkm
  rw [descFact_eq_choose_mul_fact, descFact_eq_choose_mul_fact] at hd
  have h3 : (q ^ k * choose m k) * fact k < (p ^ k * choose r k) * fact k := by
    calc (q ^ k * choose m k) * fact k = q ^ k * (choose m k * fact k) := by ac_rfl
      _ < p ^ k * (choose r k * fact k) := hd
      _ = (p ^ k * choose r k) * fact k := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right h3

/-! ## Elementary power inequalities -/

theorem two_mul_pow_le_succ_pow (k : Nat) (hk : 1 ≤ k) : 2 * k ^ k ≤ (k + 1) ^ k := by
  have hbern : ∀ j m : Nat, m ^ j + j * m ^ (j - 1) ≤ (m + 1) ^ j := by
    intro j m
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        have hstep : m ^ (j' + 1) * m + (j' + 2) * m ^ (j' + 1) =
            (m ^ (j' + 1) + (j' + 1) * m ^ j') * m + m ^ (j' + 1) := by
          have hp : m ^ j' * m = m ^ (j' + 1) := (Nat.pow_succ m j').symm
          have h1 : (j' + 1) * m ^ j' * m = (j' + 1) * m ^ (j' + 1) := by
            rw [Nat.mul_assoc, hp]
          calc m ^ (j' + 1) * m + (j' + 2) * m ^ (j' + 1)
              = m ^ (j' + 1) * m + ((j' + 1) * m ^ (j' + 1) + m ^ (j' + 1)) := by
                rw [Nat.succ_mul (j' + 1) (m ^ (j' + 1))]
            _ = (m ^ (j' + 1) * m + (j' + 1) * m ^ j' * m) + m ^ (j' + 1) := by
                rw [h1]; omega
            _ = (m ^ (j' + 1) + (j' + 1) * m ^ j') * m + m ^ (j' + 1) := by
                rw [← Nat.add_mul]
        rw [hstep]
        calc (m ^ (j' + 1) + (j' + 1) * m ^ j') * m + m ^ (j' + 1)
            ≤ (m + 1) ^ (j' + 1) * m + (m + 1) ^ (j' + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right m ih) (Nat.pow_le_pow_left (by omega) _)
          _ = (m + 1) ^ (j' + 1) * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have h := hbern k k
  cases k with
  | zero => omega
  | succ k' =>
    simp only [Nat.add_sub_cancel] at h
    have hp : (k' + 1) * (k' + 1) ^ k' = (k' + 1) ^ (k' + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem pow_three_ge_mul_pow_two : ∀ k : Nat, 4 ≤ k → k * 2 ^ k ≤ 3 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := pow_three_ge_mul_pow_two (k + 4) (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (k + 5) * (2 ^ (k + 4) * 2)
        = (2 * (k + 5)) * 2 ^ (k + 4) := by ac_rfl
      _ ≤ (3 * (k + 4)) * 2 ^ (k + 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((k + 4) * 2 ^ (k + 4)) := by ac_rfl
      _ ≤ 3 * 3 ^ (k + 4) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 4) * 3 := by ac_rfl

theorem pow_two_ge_two_mul : ∀ k : Nat, 3 ≤ k → 2 * k ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := pow_two_ge_two_mul (k + 3) (by omega)
    rw [Nat.pow_succ]
    omega

/-! ## Exact Section 2, 4, 5, and 6 arithmetic inequalities in `Nat` -/

theorem Np_sub_k_ge_k {k : Nat} (hk : 2 ≤ k) : k ≤ Np k - k := by
  unfold Np
  have : 2 * k ≤ k * k := by rw [Nat.mul_comm 2 k]; exact Nat.mul_le_mul_left k hk
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem choose_ge_n {k : Nat} (hk : 2 ≤ k) : Np k ≤ np k := by
  unfold np
  have h2k : 2 * k ≤ Np k := by
    have := Np_sub_k_ge_k hk; omega
  have hstep : ∀ a b, 1 ≤ a → a ≤ b → 2 * b ≤ Np k →
      choose (Np k) a ≤ choose (Np k) b := by
    intro a b ha hab hsum
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m ham ih =>
      have hpos : choose (Np k) m ≤ choose (Np k) (m + 1) := by
        have hm := choose_succ_right_eq (Np k) m
        have hle : m + 1 ≤ Np k - m := by
          have : m.succ = m + 1 := rfl
          omega
        have hmul : choose (Np k) m * (m + 1) ≤ choose (Np k) m * (Np k - m) :=
          Nat.mul_le_mul_left _ hle
        rw [← hm] at hmul
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      exact Nat.le_trans (ih (by omega)) hpos
  have h1 := hstep 1 k (by omega) (by omega) h2k
  rwa [choose_one_right] at h1

theorem np_ge_10 {k : Nat} (hk : 2 ≤ k) : 10 ≤ np k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have h3 : 3 ≤ k := by omega
    have hN : 11 ≤ Np k := by
      unfold Np
      have : 3 * 4 ≤ k * (k + 1) := Nat.mul_le_mul h3 (by omega)
      omega
    have := choose_ge_n hk
    omega

theorem two_mul_choose_N_sub_k_lt_n {k : Nat} (hk : 2 ≤ k) :
    2 * choose (Np k - k) k < np k := by
  have hlt_lin : (k + 1) * (Np k - k) < k * Np k := by
    have hN : Np k = k * k + k - 1 := by unfold Np; rw [Nat.mul_add, Nat.mul_one]
    have hNk : Np k - k = k * k - 1 := by omega
    have hpos : 1 ≤ k * k := by
      have : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk; omega
    rw [hNk, hN, Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one,
      Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have hk_le : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
    have h4 : 4 ≤ k * k := Nat.mul_le_mul hk hk
    have hsum_pos : k + 1 ≤ k * (k * k) + k * k := by
      have : 1 ≤ k * (k * k) := Nat.mul_pos (by omega) (by omega)
      omega
    omega
  have hrat := choose_ratio_lt (p := k) (q := k + 1) (k := k) (m := Np k - k) (r := Np k)
    (by omega) hlt_lin (by omega) (Np_sub_k_ge_k hk)
  have hpow := two_mul_pow_le_succ_pow k (by omega)
  have hmul : (2 * choose (Np k - k) k) * k ^ k < np k * k ^ k := by
    calc (2 * choose (Np k - k) k) * k ^ k
        = (2 * k ^ k) * choose (Np k - k) k := by ac_rfl
      _ ≤ (k + 1) ^ k * choose (Np k - k) k := Nat.mul_le_mul_right _ hpow
      _ < k ^ k * choose (Np k) k := hrat
      _ = np k * k ^ k := by unfold np; ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem two_mul_dp_ge_np_sub_one {k : Nat} (hk : 2 ≤ k) : np k - 1 ≤ 2 * dp k := by
  have h := two_mul_choose_N_sub_k_lt_n hk
  unfold dp
  omega

theorem n_ge_two_k_B {k : Nat} (hk : 3 ≤ k) : 2 * k * Bp k ≤ np k := by
  have hN : 2 * (2 * k - 1) ≤ Np k := by
    unfold Np
    have : 3 * k ≤ k * k := by rw [Nat.mul_comm 3 k]; exact Nat.mul_le_mul_left k hk
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hrat := choose_ratio_le (p := 2) (q := 1) (k := k) (m := Np k) (r := 2 * k - 1)
    (by omega) (by omega) (by omega)
  have hpow := pow_two_ge_two_mul k hk
  have hB : 2 * k * Bp k ≤ 2 ^ k * Bp k := Nat.mul_le_mul_right _ hpow
  simp only [Nat.one_pow, Nat.one_mul] at hrat
  exact Nat.le_trans hB hrat

theorem D_ge_c_T {k c : Nat} (hk : 2 ≤ k) (hc1 : 2 ≤ c) (hc2 : c ≤ k - 1) :
    c * (np k - k) ≤ k * Dp k c := by
  by_cases hk2 : k = 2
  · omega
  by_cases hk3 : k = 3
  · subst hk3
    have hc : c = 2 := by omega
    subst hc
    decide
  have hk4 : 4 ≤ k := by omega
  have h2 : 2 * (np k - k) ≤ k * Dp k 2 := by
    have hd := two_mul_dp_ge_np_sub_one hk
    have hD2 : Dp k 2 = dp k := by unfold Dp dp; simp; omega
    rw [hD2]
    have h1 : k * (np k - 1) ≤ k * (2 * dp k) := Nat.mul_le_mul_left k hd
    have h2' : 4 * (np k - k) ≤ k * (np k - 1) := by
      calc 4 * (np k - k) ≤ 4 * (np k - 1) := Nat.mul_le_mul_left 4 (by omega)
        _ ≤ k * (np k - 1) := Nat.mul_le_mul_right _ hk4
    have h3 : 2 * (2 * (np k - k)) ≤ 2 * (k * dp k) := by
      calc 2 * (2 * (np k - k)) = 4 * (np k - k) := by omega
        _ ≤ k * (np k - 1) := h2'
        _ ≤ k * (2 * dp k) := h1
        _ = 2 * (k * dp k) := by ac_rfl
    omega
  have hend : (k - 1) * (np k - k) ≤ k * Dp k (k - 1) := by
    have hN3 : 3 * (3 * k - 1) ≤ 2 * Np k := by
      unfold Np
      have hquad : 7 * k ≤ 2 * (k * k) := by
        have : 4 * k ≤ k * k := by rw [Nat.mul_comm 4 k]; exact Nat.mul_le_mul_left k hk4
        omega
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hrat := choose_ratio_le (p := 3) (q := 2) (k := k) (m := Np k) (r := 3 * k - 1)
      hN3 (by omega) (by omega)
    have hpow := pow_three_ge_mul_pow_two k hk4
    have hnk : k * choose (3 * k - 1) k ≤ np k := by
      have hmul : (k * choose (3 * k - 1) k) * 2 ^ k ≤ np k * 2 ^ k := by
        calc (k * choose (3 * k - 1) k) * 2 ^ k
            = (k * 2 ^ k) * choose (3 * k - 1) k := by ac_rfl
          _ ≤ 3 ^ k * choose (3 * k - 1) k := Nat.mul_le_mul_right _ hpow
          _ ≤ 2 ^ k * choose (Np k) k := hrat
          _ = np k * 2 ^ k := by unfold np; ac_rfl
      have hpos2 : ∀ j : Nat, 0 < 2 ^ j := by
        intro j; induction j with
        | zero => simp
        | succ _ ihj => exact Nat.mul_pos ihj (by omega)
      exact Nat.le_of_mul_le_mul_right hmul (hpos2 k)
    have hsub : Np k - (k - 1 - 1) * k = 3 * k - 1 := by
      unfold Np
      have : (k - 1 - 1) * k + 3 * k = k * (k + 1) := by
        rw [← Nat.add_mul]
        have : k - 1 - 1 + 3 = k + 1 := by omega
        rw [this, Nat.mul_comm]
      omega
    unfold Dp
    rw [hsub]
    have hcl : choose (3 * k - 1) k + (k - 1 - 1) ≤ np k := by
      have h2' : 1 ≤ choose (3 * k - 1) k := choose_pos (by omega)
      have hsplit : k * choose (3 * k - 1) k = choose (3 * k - 1) k + (k - 1) * choose (3 * k - 1) k := by
        have hk_eq : 1 + (k - 1) = k := by omega
        have := Nat.add_mul 1 (k - 1) (choose (3 * k - 1) k)
        rwa [hk_eq, Nat.one_mul] at this
      have : k - 1 ≤ (k - 1) * choose (3 * k - 1) k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hkn : k * (np k - choose (3 * k - 1) k - (k - 1 - 1)) =
        k * np k - k * choose (3 * k - 1) k - k * (k - 1 - 1) := by
      rw [Nat.mul_sub, Nat.mul_sub]
    rw [hkn]
    have h1 : (k - 1) * np k + k * choose (3 * k - 1) k ≤ k * np k := by
      have hk_eq : (k - 1) + 1 = k := by omega
      have hsp := Nat.add_mul (k - 1) 1 (np k)
      rw [hk_eq, Nat.one_mul] at hsp
      omega
    have h2' : k * (k - 1 - 1) ≤ (k - 1) * k := by
      rw [Nat.mul_comm (k - 1) k]
      exact Nat.mul_le_mul_left k (by omega)
    have h3 : (k - 1) * (np k - k) = (k - 1) * np k - (k - 1) * k := Nat.mul_sub _ _ _
    omega
  have hconv : ∀ m : Nat, choose (m + k) k - choose m k ≤
      choose (m + 2 * k) k - choose (m + k) k := by
    have hdiff_mono : ∀ t a b : Nat, a ≤ b →
        choose (a + t) k - choose a k ≤ choose (b + t) k - choose b k := by
      intro t
      induction t with
      | zero => intro a b _; simp
      | succ t ih =>
        intro a b hab
        have hstep : ∀ x, choose (x + (t + 1)) k =
            choose (x + t) k + choose (x + t) (k - 1) := by
          intro x
          have : x + (t + 1) = (x + t) + 1 := by omega
          rw [this]
          cases k with
          | zero => omega
          | succ k' => simp [choose]; omega
        have ha1 : choose a k ≤ choose (a + t) k := choose_le_choose_right k (by omega)
        have hb1 : choose b k ≤ choose (b + t) k := choose_le_choose_right k (by omega)
        have hcm : choose (a + t) (k - 1) ≤ choose (b + t) (k - 1) :=
          choose_le_choose_right (k - 1) (by omega)
        have hih := ih a b hab
        rw [hstep a, hstep b]
        omega
    intro m
    have h := hdiff_mono k m (m + k) (by omega)
    have : m + k + k = m + 2 * k := by omega
    rw [this] at h
    exact h
  have hdiff_dec : ∀ j : Nat, 2 ≤ j → j + 2 ≤ k - 1 →
      Dp k (j + 2) + Dp k j ≤ 2 * Dp k (j + 1) := by
    intro j hj1 hj2
    unfold Dp
    let m := Np k - (j + 1) * k
    have hjk_le : (j + 1) * k ≤ Np k := by
      unfold Np
      have : (j + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
      have : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
      rw [Nat.one_mul] at this
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hm1 : Np k - j * k = m + k := by
      have : j * k + k = (j + 1) * k := by rw [Nat.succ_mul]
      dsimp [m]; omega
    have hm2 : Np k - (j - 1) * k = m + 2 * k := by
      have : (j - 1) * k + 2 * k = (j + 1) * k := by
        rw [← Nat.add_mul, show j - 1 + 2 = j + 1 by omega]
      dsimp [m]; omega
    rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, hm1, hm2]
    have hc_le1 : choose m k ≤ choose (m + k) k := choose_le_choose_right k (by omega)
    have hc_le2 : choose (m + k) k ≤ choose (m + 2 * k) k := choose_le_choose_right k (by omega)
    have hc_top : choose (m + 2 * k) k + (j - 1) ≤ np k := by
      have hstep_pos : ∀ r s : Nat, k ≤ s → choose s k + r ≤ choose (s + r) k := by
        intro r
        induction r with
        | zero => intro s _; simp
        | succ r ih =>
          intro s hs
          have h1 := ih s hs
          have hpos : 1 ≤ choose (s + r) (k - 1) := choose_pos (by omega)
          have hp : choose (s + r + 1) k = choose (s + r) k + choose (s + r) (k - 1) := by
            cases k with
            | zero => omega
            | succ k' => simp [choose]; omega
          have : s + (r + 1) = s + r + 1 := by omega
          rw [this, hp]
          omega
      have hlow : k ≤ Np k - (j - 1) * k := by
        have h1 : (j - 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
        have h2' : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
        rw [Nat.one_mul] at h2'
        have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
        unfold Np; rw [Nat.mul_add, Nat.mul_one]; omega
      have hsp := hstep_pos ((j - 1) * k) (Np k - (j - 1) * k) hlow
      have hadd : Np k - (j - 1) * k + (j - 1) * k = Np k := by omega
      rw [hadd] at hsp
      have : j - 1 ≤ (j - 1) * k := Nat.le_mul_of_pos_right _ (by omega)
      have hm2' : m + 2 * k = Np k - (j - 1) * k := hm2.symm
      rw [hm2']; unfold np; omega
    have hcv := hconv m
    have hc_le_top2 : choose (m + k) k + j ≤ np k := by
      have h1 : np k ≥ choose (m + 2 * k) k + (j - 1) := hc_top
      have h2 : choose (m + k) k + 1 ≤ choose (m + 2 * k) k := by
        have hstep_pos : ∀ s : Nat, k ≤ s → choose s k + 1 ≤ choose (s + k) k := by
          intro s hs
          have hp : choose (s + 1) k = choose s k + choose s (k - 1) := by
            cases k with | zero => omega | succ k' => simp [choose]; omega
          have hpos : 1 ≤ choose s (k - 1) := choose_pos (by omega)
          have hle : choose (s + 1) k ≤ choose (s + k) k := choose_le_choose_right k (by omega)
          omega
        have := hstep_pos (m + k) (by
          have : k ≤ m := by
            have h1' : (j + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
            have h2' : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
            rw [Nat.one_mul] at h2'
            have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
            have hm_eq : m = Np k - (j + 1) * k := rfl
            rw [hm_eq]; unfold Np; rw [Nat.mul_add, Nat.mul_one]; omega
          omega)
        rwa [show m + k + k = m + 2 * k by omega] at this
      omega
    have hc_le_top3 : choose m k + (j + 1) ≤ np k := by
      have hstep_pos : ∀ s : Nat, k ≤ s → choose s k + 1 ≤ choose (s + k) k := by
        intro s hs
        have hp : choose (s + 1) k = choose s k + choose s (k - 1) := by
          cases k with | zero => omega | succ k' => simp [choose]; omega
        have hpos : 1 ≤ choose s (k - 1) := choose_pos (by omega)
        have hle : choose (s + 1) k ≤ choose (s + k) k := choose_le_choose_right k (by omega)
        omega
      have hkm : k ≤ m := by
        have h1' : (j + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
        have h2' : (k - 1) * k + 1 * k = k * k := by rw [← Nat.add_mul, show k - 1 + 1 = k by omega]
        rw [Nat.one_mul] at h2'
        have : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
        have hm_eq : m = Np k - (j + 1) * k := rfl
        rw [hm_eq]; unfold Np; rw [Nat.mul_add, Nat.mul_one]; omega
      have := hstep_pos m hkm
      omega
    have hm_def : Np k - (j + 1) * k = m := rfl
    rw [hm_def]
    omega
  have hsecant : ∀ (a b : Nat) (f : Nat → Nat),
      a ≤ b →
      (∀ j, a ≤ j → j + 2 ≤ b → f (j + 2) + f j ≤ 2 * f (j + 1)) →
      ∀ x, a ≤ x → x ≤ b → (b - a) * f x ≥ (b - x) * f a + (x - a) * f b := by
    intro a b f hab hcc x hax hxb
    have hslopes : ∀ j1 j2, a ≤ j1 → j1 ≤ j2 → j2 + 1 ≤ b →
        (f (j2 + 1) : Int) - f j2 ≤ (f (j1 + 1) : Int) - f j1 := by
      intro j1 j2 hj1 h12 hj2
      induction h12 with
      | refl => exact Int.le_refl _
      | @step m hm ih =>
        have h1 : (f (m + 2) : Int) + f m ≤ 2 * f (m + 1) :=
          Int.ofNat_le.mpr (hcc m (Nat.le_trans hj1 hm) (by omega))
        have h2 := ih (by omega)
        have hm1 : m.succ = m + 1 := rfl
        have hm2 : m.succ + 1 = m + 2 := rfl
        rw [hm1, hm2]
        omega
    have htel : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
        ((v - u : Nat) : Int) * ((f (u + 1) : Int) - f u) ≥ (f v : Int) - f u := by
      intro u v hau huv hvb
      induction huv with
      | refl => simp
      | @step m hum ih =>
        have hih := ih (by omega)
        have hs := hslopes u m hau hum (by omega)
        have h1_eq : (m + 1 - u : Nat) = (m - u : Nat) + 1 := by
          have : u ≤ m := hum; omega
        have hcast : ((m + 1 - u : Nat) : Int) = ((m - u : Nat) : Int) + 1 := by
          rw [h1_eq]; rfl
        have hms : m.succ = m + 1 := rfl
        rw [hms]
        rw [hcast, Int.add_mul, Int.one_mul]
        omega
    have htel_lo : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
        (f v : Int) - f u ≥ ((v - u : Nat) : Int) * ((f v : Int) - f (v - 1)) := by
      intro u v hau huv hvb
      have hsum : ∀ d, u + d ≤ v →
          (f (u + d) : Int) - f u ≥ (d : Int) * ((f (u + d) : Int) - f (u + d - 1)) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have h1 := ihd (by omega)
          cases d with
          | zero => simp
          | succ d' =>
            have hs := hslopes (u + d') (u + d' + 1) (by omega) (by omega) (by omega)
            have hstep : (f (u + (d' + 1)) : Int) - f (u + (d' + 1) - 1) ≥
                (f (u + (d' + 2)) : Int) - f (u + (d' + 2) - 1) := by
              rw [show u + (d' + 1) - 1 = u + d' by omega,
                  show u + (d' + 2) - 1 = u + d' + 1 by omega]
              have h1eq : u + (d' + 1) = u + d' + 1 := by omega
              have h2eq : u + (d' + 2) = u + d' + 1 + 1 := by omega
              rw [h1eq, h2eq]
              omega
            have hmul : ((d' + 1 : Nat) : Int) * ((f (u + (d' + 1)) : Int) - f (u + (d' + 1) - 1)) ≥
                ((d' + 1 : Nat) : Int) * ((f (u + (d' + 2)) : Int) - f (u + (d' + 2) - 1)) :=
              Int.mul_le_mul_of_nonneg_left hstep (by omega)
            have hadd : ((d' + 2 : Nat) : Int) = ((d' + 1 : Nat) : Int) + 1 := rfl
            rw [hadd, Int.add_mul, Int.one_mul, show u + (d' + 2) - 1 = u + (d' + 1) by omega]
            rw [show u + (d' + 1) - 1 = u + d' by omega] at h1
            have hnorm : u + (d' + 1) = u + d' + 1 := by omega
            have hnorm2 : u + (d' + 2) = u + d' + 1 + 1 := by omega
            rw [hnorm2, hnorm] at hmul ⊢
            rw [show u + d' + 1 - 1 = u + d' by omega,
                show u + d' + 1 + 1 - 1 = u + d' + 1 by omega] at hmul
            rw [hnorm] at h1
            omega
      have := hsum (v - u) (by omega)
      rwa [show u + (v - u) = v by omega] at this
    by_cases hxa : x = a
    · subst x; simp
    by_cases hxb' : x = b
    · subst x; simp
    have h1 := htel_lo a x (Nat.le_refl a) hax hxb
    have h2 := htel x b hax hxb (Nat.le_refl b)
    have hstep := hslopes (x - 1) x (by omega) (by omega) (by omega)
    rw [show x - 1 + 1 = x by omega] at hstep
    have hA : ((b - x : Nat) : Int) * ((f x : Int) - f a) ≥
        ((b - x : Nat) : Int) * (((x - a : Nat) : Int) * ((f x : Int) - f (x - 1))) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have hB : ((x - a : Nat) : Int) * (((b - x : Nat) : Int) * ((f x : Int) - f (x - 1))) ≥
        ((x - a : Nat) : Int) * (((b - x : Nat) : Int) * ((f (x + 1) : Int) - f x)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hstep (by omega)) (by omega)
    have hC : ((x - a : Nat) : Int) * (((b - x : Nat) : Int) * ((f (x + 1) : Int) - f x)) ≥
        ((x - a : Nat) : Int) * ((f b : Int) - f x) :=
      Int.mul_le_mul_of_nonneg_left h2 (by omega)
    have hEq : ((b - x : Nat) : Int) * (((x - a : Nat) : Int) * ((f x : Int) - f (x - 1))) =
        ((x - a : Nat) : Int) * (((b - x : Nat) : Int) * ((f x : Int) - f (x - 1))) := by ac_rfl
    have hMain : ((b - x : Nat) : Int) * ((f x : Int) - f a) ≥
        ((x - a : Nat) : Int) * ((f b : Int) - f x) := by omega
    have hNat : ((b - a : Nat) : Int) * (f x : Int) ≥
        ((b - x : Nat) : Int) * (f a : Int) + ((x - a : Nat) : Int) * (f b : Int) := by
      have hab_eq : ((b - a : Nat) : Int) = ((b - x : Nat) : Int) + ((x - a : Nat) : Int) := by omega
      rw [hab_eq, Int.add_mul]
      rw [Int.mul_sub, Int.mul_sub] at hMain
      omega
    exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_add] using hNat)
  have hsec := hsecant 2 (k - 1) (Dp k) (by omega) hdiff_dec c hc1 hc2
  have hmul_pos : 0 < k - 1 - 2 := by omega
  have hL : (k - 1 - 2) * (c * (np k - k)) ≤ (k - 1 - 2) * (k * Dp k c) := by
    have hlin : (k - 1 - c) * 2 + (c - 2) * (k - 1) = (k - 1 - 2) * c := by
      have hi : ((k - 1 - c : Nat) : Int) * 2 + ((c - 2 : Nat) : Int) * ((k - 1 : Nat) : Int) =
          ((k - 1 - 2 : Nat) : Int) * (c : Int) := by
        rw [show ((k - 1 - c : Nat) : Int) = (k : Int) - 1 - c by omega,
            show ((c - 2 : Nat) : Int) = (c : Int) - 2 by omega,
            show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega,
            show ((k - 1 - 2 : Nat) : Int) = (k : Int) - 3 by omega]
        simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
        rw [Int.mul_comm (k : Int) (c : Int)]
        omega
      exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hi)
    calc (k - 1 - 2) * (c * (np k - k))
        = ((k - 1 - 2) * c) * (np k - k) := by ac_rfl
      _ = ((k - 1 - c) * 2 + (c - 2) * (k - 1)) * (np k - k) := by rw [← hlin]
      _ = (k - 1 - c) * (2 * (np k - k)) + (c - 2) * ((k - 1) * (np k - k)) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ (k - 1 - c) * (k * Dp k 2) + (c - 2) * (k * Dp k (k - 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ hend)
      _ = k * ((k - 1 - c) * Dp k 2 + (c - 2) * Dp k (k - 1)) := by
          rw [Nat.mul_add]; congr 1 <;> ac_rfl
      _ ≤ k * ((k - 1 - 2) * Dp k c) := Nat.mul_le_mul_left k hsec
      _ = (k - 1 - 2) * (k * Dp k c) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hL hmul_pos

theorem D_k_ge_half {k : Nat} (hk : 2 ≤ k) :
    (2 * k - 1) * (np k - k) ≤ 2 * k * Dp k k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  have hk3 : 3 ≤ k := by omega
  have hnB := n_ge_two_k_B hk3
  have hsub : Np k - (k - 1) * k = 2 * k - 1 := by
    unfold Np
    have : (k - 1) * k + 2 * k = k * (k + 1) := by
      rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega, Nat.mul_comm]
    omega
  unfold Dp
  rw [hsub]
  change (2 * k - 1) * (np k - k) ≤ 2 * k * (np k - Bp k - (k - 1))
  have hcl : Bp k + (k - 1) ≤ np k := by
    have h1 := choose_ge_n hk
    have h2 := Np_sub_k_ge_k hk
    have h3 : 2 * Bp k ≤ 2 * k * Bp k := Nat.mul_le_mul_right _ (by omega)
    have h4 : k ≤ 2 * k * Bp k := by
      have : 1 ≤ Bp k := choose_pos (by omega)
      have h5 : k * 1 ≤ k * (2 * Bp k) := Nat.mul_le_mul_left k (by omega)
      have h6 : k * (2 * Bp k) = 2 * k * Bp k := by ac_rfl
      omega
    omega
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
  have h1 : 2 * k * np k = (2 * k - 1) * np k + np k := by
    have hk_eq : (2 * k - 1) + 1 = 2 * k := by omega
    have hsp := Nat.add_mul (2 * k - 1) 1 (np k)
    rwa [hk_eq, Nat.one_mul] at hsp
  have h2 : 2 * k * (k - 1) + k = (2 * k - 1) * k := by
    have hA : 2 * k * (k - 1) + 2 * k * 1 = 2 * k * k := by
      rw [← Nat.mul_add, show k - 1 + 1 = k by omega]
    rw [Nat.mul_one] at hA
    have hB : (2 * k - 1) * k + k = 2 * k * k := by
      rw [show 2 * k * k = ((2 * k - 1) + 1) * k by congr 1; omega, Nat.add_mul, Nat.one_mul]
    omega
  have h3 : (2 * k - 1) * k ≤ (2 * k - 1) * np k := by
    have := choose_ge_n hk; have := Np_sub_k_ge_k hk
    exact Nat.mul_le_mul_left _ (by omega)
  have h4 : 2 * k * Bp k + 2 * k * (k - 1) ≤ 2 * k * np k := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcl
  rw [Nat.sub_sub]
  omega

theorem hasanvand_arith (C : Nat) :
    let k := C + 2
    C * (np k - k) + k < k * (2 * dp k) := by
  intro k
  have hk : 2 ≤ k := by omega
  have hd := two_mul_dp_ge_np_sub_one hk
  calc C * (np k - k) + k
      ≤ C * (np k - 1) + k := Nat.add_le_add_right (Nat.mul_le_mul_left C (by omega)) k
    _ < (C + 2) * (np k - 1) := by
        rw [Nat.add_mul C 2 _]
        have := choose_ge_n hk
        have := Np_sub_k_ge_k hk
        omega
    _ ≤ k * (2 * dp k) := Nat.mul_le_mul_left k hd

theorem edge_drop_Hk_arith {k : Nat} (hk : 2 ≤ k) :
    (k + 1) * (np k - Bp k - (k - 1)) > k * (np k - k - 1) := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  have hnB := n_ge_two_k_B (by omega : 3 ≤ k)
  have h1 : (k + 1) * Bp k + (k + 1) * (k - 1) < np k + k * (k + 1) := by
    have : (k + 1) * Bp k ≤ 2 * k * Bp k := Nat.mul_le_mul_right _ (by omega)
    have : (k + 1) * (k - 1) < k * (k + 1) := by
      rw [Nat.mul_comm k (k + 1)]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hsub : Bp k + (k - 1) ≤ np k := by
    have h1 := choose_ge_n hk
    have h2 := Np_sub_k_ge_k hk
    have h3 : 2 * Bp k ≤ 2 * k * Bp k := Nat.mul_le_mul_right _ (by omega)
    have h4 : k ≤ 2 * k * Bp k := by
      have : 1 ≤ Bp k := choose_pos (by omega)
      have : k * 1 ≤ k * (2 * Bp k) := Nat.mul_le_mul_left k (by omega)
      have : k * (2 * Bp k) = 2 * k * Bp k := by ac_rfl
      omega
    omega
  have hL : (k + 1) * (np k - Bp k - (k - 1)) =
      (k + 1) * np k - (k + 1) * Bp k - (k + 1) * (k - 1) := by
    rw [Nat.mul_sub, Nat.mul_sub]
  have hR : k * (np k - k - 1) = k * np k - k * k - k := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
  rw [hL, hR]
  have hkn1 : (k + 1) * np k = k * np k + np k := by rw [Nat.add_mul, Nat.one_mul]
  have hkk1 : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
  have hkk_le : k * k + k ≤ k * np k := by
    have := choose_ge_n hk; have := Np_sub_k_ge_k hk
    have : k + 1 ≤ np k := by omega
    have := Nat.mul_le_mul_left k this
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  omega

theorem two_dp_sub_one_ge_two_T {k : Nat} (hk : 2 ≤ k) :
    2 * (np k - k) ≤ k * (2 * dp k - 1) := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  have hd := two_mul_dp_ge_np_sub_one hk
  have hn10 := np_ge_10 hk
  have h3 : 3 ≤ k := by omega
  have : 2 * (np k - k) ≤ k * (np k - 2) :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (by omega)) (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans this (Nat.mul_le_mul_left k (by omega))

theorem tau_gt_one {k : Nat} (hk : 2 ≤ k) : k < np k - k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  have hk3 : 3 ≤ k := by omega
  have := choose_ge_n hk
  unfold Np at this
  have hkk : 3 * k ≤ k * k := by rw [Nat.mul_comm 3 k]; exact Nat.mul_le_mul_left k hk3
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

end Hasanvand
