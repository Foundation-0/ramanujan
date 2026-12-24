/-!
# The sign of a permutation, from inversions

`parity p` is `true` when the self-map `p` of `Fin N` has an odd number of
inversions. For injective maps this is the usual sign of a permutation:
`parity_comp` says it is a homomorphism and `parity_swap` says every
transposition is odd. No external library is used.
-/

namespace Lop3

/-- Sum of `f` over `Fin N`. -/
def sumFin (N : Nat) (f : Fin N → Nat) : Nat := ((List.finRange N).map f).sum

/-- Injectivity, spelled out so that no library is needed. -/
def Inj {α β : Type} (f : α → β) : Prop := ∀ x y, f x = f y → x = y

/-! ### Finite sums -/

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem listSum_two_mul {α : Type} (l : List α) (f : α → Nat) :
    (l.map fun i => 2 * f i).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem listSum_zero {α : Type} (l : List α) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]

theorem listSum_comm {α β : Type} (l : List α) (m : List β) (h : α → β → Nat) :
    (l.map fun i => (m.map fun j => h i j).sum).sum
      = (m.map fun j => (l.map fun i => h i j).sum).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, listSum_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, listSum_add]

theorem listSum_perm {α : Type} {l m : List α} (h : l.Perm m) (f : α → Nat) :
    (l.map f).sum = (m.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem listSum_single {α : Type} (l : List α) (hl : l.Nodup) (a : α) (ha : a ∈ l)
    (f : α → Nat) (hf : ∀ x, x ≠ a → f x = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := (List.nodup_cons.mp hl)
    rcases List.mem_cons.mp ha with h | h
    · subst h
      have : (l.map f).sum = 0 := by
        have hz : l.map f = l.map fun _ => 0 :=
          List.map_congr_left fun x hx => hf x fun e => hb.1 (e ▸ hx)
        rw [hz, listSum_zero]
      omega
    · have hba : b ≠ a := fun e => hb.1 (e ▸ h)
      rw [hf b hba, ih hb.2 h]; omega

/-- A duplicate-free list inside another list that is no longer is a rearrangement of it. -/
theorem perm_of_nodup_subset {α : Type} [DecidableEq α] (l : List α) :
    ∀ m : List α, l.Nodup → (∀ x ∈ l, x ∈ m) → m.length ≤ l.length → l.Perm m := by
  induction l with
  | nil =>
    intro m _ _ hlen
    have : m = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    rw [this]
  | cons a l ih =>
    intro m hn hs hlen
    have ha : a ∈ m := hs a (List.mem_cons_self ..)
    have hc := List.nodup_cons.mp hn
    have hp : m.Perm (a :: m.erase a) := List.perm_cons_erase ha
    have hl := hp.length_eq
    simp only [List.length_cons] at hl hlen
    refine List.Perm.trans (List.Perm.cons a (ih (m.erase a) hc.2 ?_ (by omega))) hp.symm
    intro x hx
    have hne : x ≠ a := fun e => hc.1 (e ▸ hx)
    exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx))

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hf : Inj f) (l : List α) (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have hc := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hc.2⟩
    intro h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    exact hc.1 (hf _ _ e ▸ hx)

/-- An injective self-map of `Fin N` only rearranges `Fin N`. -/
theorem finRange_map_perm {N : Nat} (p : Fin N → Fin N) (hp : Inj p) :
    ((List.finRange N).map p).Perm (List.finRange N) :=
  perm_of_nodup_subset _ _ (nodup_map_of_inj p hp _ (List.nodup_finRange N))
    (fun x _ => List.mem_finRange x) (by simp)

theorem sumFin_reindex {N : Nat} (p : Fin N → Fin N) (hp : Inj p) (f : Fin N → Nat) :
    (sumFin N fun i => f (p i)) = sumFin N f := by
  have h := listSum_perm (finRange_map_perm p hp) f
  rw [List.map_map] at h
  exact h

/-! ### Double sums -/

/-- Sum of `h i j` over all ordered pairs. -/
def sumPairs (N : Nat) (h : Fin N → Fin N → Nat) : Nat :=
  sumFin N fun i => sumFin N fun j => h i j

theorem sumPairs_congr {N : Nat} {g h : Fin N → Fin N → Nat} (e : ∀ i j, g i j = h i j) :
    sumPairs N g = sumPairs N h := by
  have : g = h := funext fun i => funext fun j => e i j
  rw [this]

theorem sumPairs_add {N : Nat} (g h : Fin N → Fin N → Nat) :
    (sumPairs N fun i j => g i j + h i j) = sumPairs N g + sumPairs N h := by
  simp only [sumPairs, sumFin, listSum_add]

theorem sumPairs_two_mul {N : Nat} (g : Fin N → Fin N → Nat) :
    (sumPairs N fun i j => 2 * g i j) = 2 * sumPairs N g := by
  simp only [sumPairs, sumFin, listSum_two_mul]

theorem sumPairs_comm {N : Nat} (g : Fin N → Fin N → Nat) :
    (sumPairs N fun i j => g j i) = sumPairs N g :=
  listSum_comm _ _ fun i j => g j i

theorem sumPairs_reindex {N : Nat} (p : Fin N → Fin N) (hp : Inj p)
    (g : Fin N → Fin N → Nat) : (sumPairs N fun i j => g (p i) (p j)) = sumPairs N g := by
  have h1 : ∀ i, (sumFin N fun j => g i (p j)) = sumFin N (g i) :=
    fun i => sumFin_reindex p hp (g i)
  simp only [sumPairs, h1]
  exact sumFin_reindex p hp fun i => sumFin N (g i)

/-- A symmetric sum with zero diagonal is twice its part above the diagonal. -/
theorem sumPairs_symm {N : Nat} (h : Fin N → Fin N → Nat) (hs : ∀ i j, h i j = h j i)
    (hd : ∀ i, h i i = 0) :
    sumPairs N h = 2 * sumPairs N fun i j => if i < j then h i j else 0 := by
  have e : ∀ i j, h i j = (if i < j then h i j else 0) + (if j < i then h j i else 0) := by
    intro i j
    by_cases h1 : i < j
    · have h2 : ¬ j < i := by omega
      simp [h1, h2]
    · by_cases h2 : j < i
      · simp [h1, h2, hs i j]
      · have : i = j := by omega
        subst this
        simp [hd]
  rw [sumPairs_congr e, sumPairs_add,
    sumPairs_comm fun i j => if i < j then h i j else 0]
  omega

/-! ### Inversions and parity -/

/-- Number of pairs `i < j` whose order `p` reverses. -/
def inversions {N : Nat} (p : Fin N → Fin N) : Nat :=
  sumPairs N fun i j => if i < j ∧ p j < p i then 1 else 0

/-- `true` for an odd permutation, `false` for an even one. -/
def parity {N : Nat} (p : Fin N → Fin N) : Bool := inversions p % 2 == 1

/-- `1` when `p` reverses the order of the unordered pair `{i, j}`. -/
def disc {N : Nat} (p : Fin N → Fin N) (i j : Fin N) : Nat :=
  if (i < j ∧ p j < p i) ∨ (j < i ∧ p i < p j) then 1 else 0

theorem disc_symm {N : Nat} (p : Fin N → Fin N) (i j : Fin N) : disc p i j = disc p j i := by
  unfold disc
  split <;> split <;> first | rfl | (exfalso; omega)

theorem disc_self {N : Nat} (p : Fin N → Fin N) (i : Fin N) : disc p i i = 0 := by
  unfold disc
  split
  · exfalso; omega
  · rfl

theorem two_mul_inversions {N : Nat} (p : Fin N → Fin N) :
    sumPairs N (disc p) = 2 * inversions p := by
  rw [sumPairs_symm _ (disc_symm p) (disc_self p)]
  congr 1
  apply sumPairs_congr
  intro i j
  unfold disc
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem disc_comp {N : Nat} (p q : Fin N → Fin N) (hp : Inj p) (hq : Inj q) (i j : Fin N) :
    disc (fun x => p (q x)) i j + 2 * (disc p (q i) (q j) * disc q i j)
      = disc p (q i) (q j) + disc q i j := by
  by_cases e : i = j
  · subst e; simp [disc_self]
  · have h1 : q i ≠ q j := fun h => e (hq _ _ h)
    have h2 : p (q i) ≠ p (q j) := fun h => h1 (hp _ _ h)
    unfold disc
    dsimp only
    split <;> split <;> split <;> first | rfl | (exfalso; omega)

theorem inversions_comp {N : Nat} (p q : Fin N → Fin N) (hp : Inj p) (hq : Inj q) :
    ∃ k, inversions (fun x => p (q x)) + 2 * k = inversions p + inversions q := by
  refine ⟨sumPairs N fun i j => if i < j then disc p (q i) (q j) * disc q i j else 0, ?_⟩
  have h := sumPairs_congr (disc_comp p q hp hq)
  rw [sumPairs_add, sumPairs_add, sumPairs_two_mul, two_mul_inversions, two_mul_inversions,
    sumPairs_reindex q hq (disc p), two_mul_inversions,
    sumPairs_symm (fun i j => disc p (q i) (q j) * disc q i j)
      (fun i j => by rw [disc_symm p, disc_symm q]) (fun i => by simp [disc_self])] at h
  omega

/-- **Parity is a homomorphism.** -/
theorem parity_comp {N : Nat} (p q : Fin N → Fin N) (hp : Inj p) (hq : Inj q) :
    parity (fun x => p (q x)) = (parity p ^^ parity q) := by
  obtain ⟨k, hk⟩ := inversions_comp p q hp hq
  unfold parity
  rcases Nat.mod_two_eq_zero_or_one (inversions p) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (inversions q) with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one (inversions fun x => p (q x)) with h3 | h3 <;>
  first | (rw [h1, h2, h3]; rfl) | (exfalso; omega)

theorem parity_id {N : Nat} : parity (fun x : Fin N => x) = false := by
  have h := parity_comp (fun x : Fin N => x) (fun x => x) (fun _ _ h => h) (fun _ _ h => h)
  cases hb : parity (fun x : Fin N => x) <;> simp_all

/-! ### Transpositions are odd -/

/-- Exchange `a` and `b`, fix everything else. -/
def swap {N : Nat} (a b : Fin N) (x : Fin N) : Fin N :=
  if x = a then b else if x = b then a else x

theorem swap_swap {N : Nat} (a b x : Fin N) : swap a b (swap a b x) = x := by
  unfold swap
  split <;> split <;> (try split) <;> simp_all

theorem swap_inj {N : Nat} (a b : Fin N) : Inj (swap a b) := by
  intro x y h
  rw [← swap_swap a b x, h, swap_swap]

theorem parity_swap_first {N : Nat} (h : 1 < N) :
    parity (swap (⟨0, by omega⟩ : Fin N) ⟨1, h⟩) = true := by
  have hv : ∀ x : Fin N, (swap (⟨0, by omega⟩ : Fin N) ⟨1, h⟩ x).val
      = if x.val = 0 then 1 else if x.val = 1 then 0 else x.val := by
    intro x
    simp only [swap, Fin.ext_iff]
    split
    · rfl
    · split <;> rfl
  have e : ∀ i j : Fin N,
      (if i < j ∧ swap (⟨0, by omega⟩ : Fin N) ⟨1, h⟩ j < swap (⟨0, by omega⟩ : Fin N) ⟨1, h⟩ i
        then 1 else 0) = if i.val = 0 ∧ j.val = 1 then 1 else 0 := by
    intro i j
    simp only [Fin.lt_def, hv]
    by_cases c : i.val = 0 ∧ j.val = 1
    · simp [c.1, c.2]
    · rw [ite_eq_right c, ite_eq_right]
      intro hh
      apply c
      obtain ⟨h1, h2⟩ := hh
      repeat' split at h2
      all_goals omega
  have : inversions (swap (⟨0, by omega⟩ : Fin N) ⟨1, h⟩) = 1 := by
    unfold inversions
    rw [sumPairs_congr e]
    unfold sumPairs sumFin
    rw [listSum_single _ (List.nodup_finRange N) ⟨0, by omega⟩ (List.mem_finRange _)]
    · rw [listSum_single _ (List.nodup_finRange N) ⟨1, h⟩ (List.mem_finRange _)]
      · simp
      · intro j hj
        have hj' : j.val ≠ 1 := fun e => hj (Fin.ext e)
        simp [hj']
    · intro i hi
      have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp only [hi', false_and, ite_false]
      exact listSum_zero _
  unfold parity
  rw [this]; rfl

/-- **Every transposition is odd.** -/
theorem parity_swap {N : Nat} (a b : Fin N) (hab : a ≠ b) : parity (swap a b) = true := by
  have hN : 1 < N := by
    have := a.isLt; have := b.isLt
    have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    omega
  let z : Fin N := ⟨0, by omega⟩
  let o : Fin N := ⟨1, hN⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  let b' := swap z a b
  have hb' : b' ≠ z := by
    intro e
    have : swap z a b = swap z a a := by
      show b' = _
      rw [e]; simp only [swap]; split <;> simp_all
    exact hab (swap_inj z a _ _ this).symm
  let c : Fin N → Fin N := fun x => swap z a (swap o b' x)
  have hc : Inj c := fun x y h => swap_inj o b' _ _ (swap_inj z a _ _ h)
  have cz : c z = a := by
    have : swap o b' z = z := by simp [swap, hzo, hb'.symm]
    show swap z a (swap o b' z) = a
    rw [this]; simp [swap]
  have co : c o = b := by
    have : swap o b' o = b' := by simp [swap]
    show swap z a (swap o b' o) = b
    rw [this]; exact swap_swap z a b
  have e : (fun x => swap a b (c x)) = fun x => c (swap z o x) := by
    funext x
    by_cases h1 : x = z
    · subst h1
      have : swap z o z = o := by simp [swap]
      rw [this, cz, co]; simp [swap]
    · by_cases h2 : x = o
      · subst h2
        have : swap z o o = z := by simp [swap]
        rw [this, cz, co]; simp [swap]
      · have h3 : c x ≠ a := fun h => h1 (hc _ _ (h.trans cz.symm))
        have h4 : c x ≠ b := fun h => h2 (hc _ _ (h.trans co.symm))
        simp [swap, h1, h2, h3, h4]
  have h1 := parity_comp (swap a b) c (swap_inj a b) hc
  have h2 := parity_comp c (swap z o) hc (swap_inj z o)
  rw [e, h2, parity_swap_first hN] at h1
  cases h3 : parity c <;> cases h4 : parity (swap a b) <;> simp_all

/-- Compose a list of transpositions. -/
def swapProduct {N : Nat} : List (Fin N × Fin N) → Fin N → Fin N
  | [], x => x
  | s :: l, x => swap s.1 s.2 (swapProduct l x)

theorem swapProduct_inj {N : Nat} (l : List (Fin N × Fin N)) : Inj (swapProduct l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons s l ih => exact fun x y h => ih _ _ (swap_inj _ _ _ _ h)

/-- `parity` counts transpositions mod 2, whichever factorization is used. -/
theorem parity_swapProduct {N : Nat} (l : List (Fin N × Fin N)) (hl : ∀ s ∈ l, s.1 ≠ s.2) :
    parity (swapProduct l) = (l.length % 2 == 1) := by
  induction l with
  | nil => exact parity_id
  | cons s l ih =>
    have h := parity_comp (swap s.1 s.2) (swapProduct l) (swap_inj _ _) (swapProduct_inj l)
    have e : swapProduct (s :: l) = fun x => swap s.1 s.2 (swapProduct l x) := rfl
    rw [e, h, parity_swap _ _ (hl s (List.mem_cons_self ..)),
      ih fun t ht => hl t (List.mem_cons_of_mem _ ht), List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one l.length with h1 | h1
    · have : (l.length + 1) % 2 = 1 := by omega
      rw [h1, this]; rfl
    · have : (l.length + 1) % 2 = 0 := by omega
      rw [h1, this]; rfl

end Lop3
