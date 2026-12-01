module

public import TuringJump.Cohen.Insertion.Fibers

/-! A finite residual codec for insertion with an arbitrary fixed source. The source is fixed
before the output and residual words. A true mask is possible only when the output equals the next
source bit; residual bits record exactly those genuine binary choices. Infinite generic-filter
transport is separate from these finite inverse laws. -/

@[expose] public section
namespace TuringJump.CohenInsertion.AdaptiveResidual

def zeros : List Bool → ℕ
  | [] => 0
  | true :: m => zeros m
  | false :: m => zeros m + 1

/-- Source-side data are a finite mask and exactly its consumed filler bits. -/
def Legal (m f : List Bool) : Prop := f.length = zeros m

@[simp] theorem zeros_append (m n : List Bool) : zeros (m ++ n) = zeros m + zeros n := by
  induction m with
  | nil => simp [zeros]
  | cons b m ih => cases b <;> simp [zeros,ih,Nat.add_comm,Nat.add_left_comm]

@[simp] theorem zeros_replicate_false (n : ℕ) : zeros (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,zeros,ih]

def SourceCondition := {p : List Bool × List Bool // Legal p.1 p.2}

instance : PartialOrder SourceCondition where
  le p q := q.val.1 <+: p.val.1 ∧ q.val.2 <+: p.val.2
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.trans h.2⟩
  le_antisymm _ _ h g := Subtype.ext (Prod.ext (List.IsPrefix.eq_of_length_le g.1 (List.IsPrefix.length_le h.1))
    (List.IsPrefix.eq_of_length_le g.2 (List.IsPrefix.length_le h.2)))

/-- Legal source cylinders form a genuine dense suborder of the two ordinary
mask/filler word streams. Only finite false padding is used. -/
theorem sourceConditions_dense (m f : List Bool) :
    ∃ p : SourceCondition, m <+: p.val.1 ∧ f <+: p.val.2 := by
  let M := m ++ List.replicate (f.length - zeros m) false
  let F := f ++ List.replicate (zeros m - f.length) false
  have hl : Legal M F := by
    dsimp [Legal,M,F]
    rw [List.length_append,List.length_replicate,zeros_append,zeros_replicate_false]
    omega
  exact ⟨⟨(M,F),hl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- Output and adaptive residual. Malformed source data have total defaults;
inverse theorems below apply only to the actual legal source cylinders. -/
def encode (Y : ℕ → Bool) (k : ℕ) : List Bool → List Bool → List Bool × List Bool
  | [], _ => ([], [])
  | true :: m, f =>
    let q := encode Y (k+1) m f
    (Y k :: q.1, true :: q.2)
  | false :: m, [] => encode Y k m []
  | false :: m, b :: f =>
    let q := encode Y k m f
    (b :: q.1, if b = Y k then false :: q.2 else q.2)

/-- The inverse consumes one residual bit exactly at an eligible output
position, retaining its unused suffix explicitly. -/
def decode (Y : ℕ → Bool) (k : ℕ) :
    List Bool → List Bool → Option (List Bool × List Bool × List Bool)
  | [], r => some ([], [], r)
  | b :: w, r =>
    if b = Y k then
      match r with
      | [] => none
      | true :: r => do
        let q ← decode Y (k+1) w r
        pure (true :: q.1, q.2.1, q.2.2)
      | false :: r => do
        let q ← decode Y k w r
        pure (false :: q.1, b :: q.2.1, q.2.2)
    else do
      let q ← decode Y k w r
      pure (false :: q.1, b :: q.2.1, q.2.2)

/-- A target finite cylinder whose parser consumes exactly its residual word.
This is a decidable finite-data property, not an assumed inverse law. -/
def TargetCondition (Y : ℕ → Bool) :=
  {p : List Bool × List Bool // ∃ m f, decode Y 0 p.1 p.2 = some (m,f,[])}

instance (Y : ℕ → Bool) : PartialOrder (TargetCondition Y) where
  le p q := q.val.1 <+: p.val.1 ∧ q.val.2 <+: p.val.2
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.trans h.2⟩
  le_antisymm _ _ h g := Subtype.ext (Prod.ext (List.IsPrefix.eq_of_length_le g.1 (List.IsPrefix.length_le h.1))
    (List.IsPrefix.eq_of_length_le g.2 (List.IsPrefix.length_le h.2)))

/-- Every genuine source cylinder is recovered exactly, with no unused
residual. The proof permits every fixed source, including computable ones. -/
theorem decode_encode (Y : ℕ → Bool) (m f : List Bool) (h : Legal m f) (k : ℕ) :
    decode Y k (encode Y k m f).1 (encode Y k m f).2 = some (m,f,[]) := by
  induction m generalizing f k with
  | nil =>
    have hf : f = [] := List.length_eq_zero_iff.mp h
    subst f
    rfl
  | cons b m ih =>
    cases b with
    | true =>
      have ht : Legal m f := h
      simp [encode,decode,ih f ht (k+1)]
    | false =>
      cases f with
      | nil => simp [Legal,zeros] at h
      | cons a f =>
        have ht : Legal m f := Nat.succ.inj h
        by_cases ha : a = Y k <;>
          simp [encode,decode,ha,ih f ht k]

/-- Every successful decoding is legal and uses precisely an initial segment
of the supplied residual, with exact output reconstruction. -/
theorem decode_spec (Y : ℕ → Bool) (w r : List Bool) (k : ℕ)
    (m f s : List Bool) (h : decode Y k w r = some (m,f,s)) :
    Legal m f ∧ ∃ t, r = t ++ s ∧ encode Y k m f = (w,t) := by
  induction w generalizing k r m f s with
  | nil =>
    simp only [decode,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rfl,[],rfl,rfl⟩
  | cons b w ih =>
    by_cases hb : b = Y k
    · cases r with
      | nil => simp [decode,hb] at h
      | cons c r =>
        cases c with
        | true =>
          cases hq : decode Y (k+1) w r with
          | none => simp [decode,hb,hq] at h
          | some q =>
            simp only [decode,hb,ite_true,hq,bind,pure,Option.bind,
              Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            obtain ⟨hl,t,ht,he⟩ := ih r (k+1) q.1 q.2.1 q.2.2 hq
            refine ⟨hl,true :: t,?_,?_⟩
            · simp only [ht,List.cons_append]
            · simp [encode,he,hb]
        | false =>
          cases hq : decode Y k w r with
          | none => simp [decode,hb,hq] at h
          | some q =>
            simp only [decode,hb,ite_true,hq,bind,pure,Option.bind,
              Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            obtain ⟨hl,t,ht,he⟩ := ih r k q.1 q.2.1 q.2.2 hq
            refine ⟨congrArg Nat.succ hl,false :: t,?_,?_⟩
            · simp only [ht,List.cons_append]
            · simp [encode,he,hb]
    · cases hq : decode Y k w r with
      | none => simp [decode,hb,hq] at h
      | some q =>
        simp only [decode,hb,ite_false,hq,bind,pure,Option.bind,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨hl,t,ht,he⟩ := ih r k q.1 q.2.1 q.2.2 hq
        exact ⟨congrArg Nat.succ hl,t,ht,by simp [encode,he,hb]⟩

/-- Exact inverse on every fully consumed target pair. -/
theorem encode_decode (Y : ℕ → Bool) (w r : List Bool) (k : ℕ)
    (m f : List Bool) (h : decode Y k w r = some (m,f,[])) :
    Legal m f ∧ encode Y k m f = (w,r) := by
  obtain ⟨hl,t,ht,he⟩ := decode_spec Y w r k m f [] h
  simp only [List.append_nil] at ht
  subst r
  exact ⟨hl,he⟩

end TuringJump.CohenInsertion.AdaptiveResidual
