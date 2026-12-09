import Target

open PrefixNormalInsertion

private def appendBit (n : Nat) (word : Nat → Nat) (bit : Nat) (position : Nat) : Nat :=
  if position = n then bit else word position

private theorem ones_congr {first second : Nat → Nat} {start length : Nat}
    (h : ∀ position : Nat, start ≤ position → position < start + length →
      first position = second position) :
    ones first start length = ones second start length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [ones]
    rw [ih (fun position lower upper => h position lower (by omega))]
    rw [h (start + length) (by omega) (by omega)]

private theorem prefixNormal_congr {n : Nat} {first second : Nat → Nat}
    (h : ∀ position : Nat, position < n → first position = second position) :
    prefixNormal n first ↔ prefixNormal n second := by
  have counts {start length : Nat} (bound : start + length ≤ n) :
      ones first start length = ones second start length :=
    ones_congr (fun _ _ upper => h _ (by omega))
  constructor <;> intro normal start length bound
  · rw [← counts bound, ← counts (start := 0) (by omega)]
    exact normal start length bound
  · rw [counts bound, counts (start := 0) (by omega)]
    exact normal start length bound

private theorem ones_append_before {n : Nat} {word : Nat → Nat}
    {bit start length : Nat} (bound : start + length ≤ n) :
    ones (appendBit n word bit) start length = ones word start length :=
  ones_congr (fun position _ upper => ite_eq_right (by omega))

private theorem ones_append_suffix {n : Nat} {word : Nat → Nat}
    {bit start length : Nat} (endsAt : start + length = n) :
    ones (appendBit n word bit) start (length + 1) = ones word start length + bit := by
  rw [ones, ones_append_before (by omega), appendBit, endsAt, ite_eq_left rfl]

private theorem prefixNormal_append_iff {n : Nat} {word : Nat → Nat} {bit : Nat}
    (normal : prefixNormal n word) :
    prefixNormal (n + 1) (appendBit n word bit) ↔
      ∀ length : Nat, length < n →
        ones word (n - length) length + bit ≤ ones word 0 (length + 1) := by
  constructor
  · intro extended length shorter
    have h := extended (n - length) (length + 1) (by omega)
    rw [ones_append_suffix (by omega), ones_append_before (by omega)] at h
    exact h
  · intro suffixCondition start length bound
    by_cases inside : start + length ≤ n
    · rw [ones_append_before inside, ones_append_before (start := 0) (by omega)]
      exact normal start length inside
    by_cases initial : start = 0
    · subst start
      exact Nat.le_refl _
    cases length with
    | zero => exact Nat.le_refl 0
    | succ length =>
      rw [ones_append_suffix (by omega), ones_append_before (by omega)]
      have start_eq : start = n - length := by omega
      simpa only [start_eq] using suffixCondition length (by omega)

private theorem chainWord_before_insert {n slot time : Nat} {rank : Nat → Nat}
    (before : time ≤ slot) {position : Nat} :
    chainWord (insertRank n slot rank) time position =
      appendBit n (chainWord rank time) 1 position := by
  by_cases last : position = n
  · simp [chainWord, insertRank, appendBit, last, before]
  · by_cases early : rank position < slot
    · simp [chainWord, insertRank, appendBit, last, early]
    · have pending : time ≤ rank position := by omega
      have pending' : time ≤ rank position + 1 := by omega
      simp [chainWord, insertRank, appendBit, last, early, pending, pending']

private theorem chainWord_after_insert {n slot time : Nat} {rank : Nat → Nat}
    (after : slot < time) {position : Nat} :
    chainWord (insertRank n slot rank) time position =
      appendBit n (chainWord rank (time - 1)) 0 position := by
  by_cases last : position = n
  · have flipped : ¬ time ≤ slot := by omega
    simp [chainWord, insertRank, appendBit, last, flipped]
  · by_cases early : rank position < slot
    · have flipped : ¬ time ≤ rank position := by omega
      have flipped' : ¬ time - 1 ≤ rank position := by omega
      simp [chainWord, insertRank, appendBit, last, early, flipped, flipped']
    · have pending : (time ≤ rank position + 1) ↔ (time - 1 ≤ rank position) := by omega
      simp only [chainWord, insertRank, appendBit, ite_eq_right last, ite_eq_right early]
      by_cases larger : time ≤ rank position + 1
      · exact (ite_eq_left larger).trans (ite_eq_left (pending.mp larger)).symm
      · have shorter : ¬ time - 1 ≤ rank position := fun h => larger (pending.mpr h)
        exact (ite_eq_right larger).trans (ite_eq_right shorter).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro n rank slot _positive slot_bound original
  constructor
  · intro inserted time before length shorter
    have extended := (prefixNormal_congr (fun _ _ =>
      chainWord_before_insert before)).mp (inserted time (by omega))
    have h := (prefixNormal_append_iff (original time (by omega))).mp extended length shorter
    exact h
  · intro suffixCondition time time_bound
    by_cases before : time ≤ slot
    · apply (prefixNormal_congr (fun _ _ =>
        chainWord_before_insert before)).mpr
      apply (prefixNormal_append_iff (original time (by omega))).mpr
      exact suffixCondition time before
    · apply (prefixNormal_congr (fun _ _ =>
        chainWord_after_insert (by omega : slot < time))).mpr
      have normal := original (time - 1) (by omega)
      apply (prefixNormal_append_iff normal).mpr
      intro length shorter
      have h := normal (n - length) length (by omega)
      simp only [Nat.add_zero, ones]
      omega
