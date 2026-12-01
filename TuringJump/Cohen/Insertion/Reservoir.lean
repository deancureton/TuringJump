module

public import TuringJump.Cohen.Insertion.AdaptiveSemantics
public import TuringJump.Cohen.WordPairDenseEmbedding

/-! A finite dense-order re-presentation with a separate reservoir. The first target word is the
designated insertion output; only its adaptive residual and the untouched reservoir are
interleaved in the second target. -/

@[expose] public section
namespace TuringJump.CohenInsertion.Reservoir
open AdaptiveResidual

/-- Balanced inputs alternate residual and reservoir bits. Total defaults on
unbalanced lists have no role in the order and inverse results below. -/
def interleave : List Bool → List Bool → List Bool
  | [], s => s
  | r, [] => r
  | a::r, b::s => a::b::interleave r s


/-- Prefix order on the balanced interleaving reflects both original words. -/
theorem interleave_prefix_iff {r s R S : List Bool}
    (hrs : r.length = s.length) (hRS : R.length = S.length) :
    interleave r s <+: interleave R S ↔ r <+: R ∧ s <+: S := by
  induction r generalizing s R S with
  | nil => cases s <;> simp_all [interleave]
  | cons a r ih =>
    cases s with
    | nil => simp at hrs
    | cons b s =>
      have htail : r.length = s.length := by simpa using hrs
      cases R with
      | nil => cases S <;> simp_all [interleave]
      | cons c R =>
        cases S with
        | nil => simp at hRS
        | cons d S =>
          have hTail : R.length = S.length := by simpa using hRS
          simpa only [interleave,List.cons_prefix_cons] using
            (show (a = c ∧ b = d ∧ interleave r s <+: interleave R S) ↔
              (a = c ∧ r <+: R) ∧ (b = d ∧ s <+: S) from by rw [ih htail hTail]; tauto)

/-- Every finite word is a prefix of a genuinely balanced packed pair,
including odd length words and the empty cylinder. -/
theorem exists_balanced_interleave_extension (w : List Bool) :
    ∃ r s : List Bool, r.length = s.length ∧ w <+: interleave r s := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨[],[],rfl,List.prefix_refl _⟩
  | singleton a => exact ⟨[a],[false],rfl,⟨[false],rfl⟩⟩
  | cons_cons a b w ih =>
    obtain ⟨r,s,he,hw⟩ := ih
    exact ⟨a::r,b::s,by simpa using he,
      List.cons_prefix_cons.mpr ⟨rfl,List.cons_prefix_cons.mpr ⟨rfl,hw⟩⟩⟩

/-- Ordinary two independent output cylinders, ordered by reverse prefix. -/
structure PairCylinder where
  first : List Bool
  second : List Bool

@[ext] theorem PairCylinder.ext {p q : PairCylinder}
    (h1 : p.first = q.first) (h2 : p.second = q.second) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

instance : PartialOrder PairCylinder where
  le p q := q.first <+: p.first ∧ q.second <+: p.second
  le_refl _ := ⟨List.prefix_refl _,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,g.2.trans h.2⟩
  le_antisymm _ _ h g := PairCylinder.ext
    (List.IsPrefix.eq_of_length_le g.1 h.1.length_le)
    (List.IsPrefix.eq_of_length_le g.2 h.2.length_le)

/-- The untouched reservoir length matches the actual finite adaptive residual.
This is a finite decidable domain condition, not a same-extension assumption. -/
def SourceCondition (Y : ℕ → Bool) :=
  {p : AdaptiveResidual.SourceCondition × List Bool //
    p.2.length = (encode Y 0 p.1.val.1 p.1.val.2).2.length}

instance (Y : ℕ → Bool) : PartialOrder (SourceCondition Y) where
  le p q := p.val.1 ≤ q.val.1 ∧ q.val.2 <+: p.val.2
  le_refl _ := ⟨le_rfl,List.prefix_refl _⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,g.2.trans h.2⟩
  le_antisymm _ _ h g := Subtype.ext (Prod.ext (le_antisymm h.1 g.1)
    (List.IsPrefix.eq_of_length_le g.2 h.2.length_le))



/-- Keep the insertion output in coordinate zero; pack only residual and S. -/
def encodeWithReservoir (Y : ℕ → Bool) (p : SourceCondition Y) : PairCylinder :=
  let q := encode Y 0 p.val.1.val.1 p.val.1.val.2
  ⟨q.1,interleave q.2 p.val.2⟩



/-- Genuine dense-order embedding, preserving and reflecting every finite coordinate of the
original legal mask/filler pair and separate reservoir. -/
def reservoirOrderEmbedding (Y : ℕ → Bool) : SourceCondition Y ↪o PairCylinder where
  toFun := encodeWithReservoir Y
  inj' := by
    intro p q he
    have h1 := congrArg PairCylinder.first he
    have h2 := congrArg PairCylinder.second he
    change interleave (encode Y 0 p.val.1.val.1 p.val.1.val.2).2 p.val.2 =
      interleave (encode Y 0 q.val.1.val.1 q.val.1.val.2).2 q.val.2 at h2
    have hpq := (interleave_prefix_iff p.property.symm q.property.symm).mp
      (show interleave (encode Y 0 p.val.1.val.1 p.val.1.val.2).2 p.val.2 <+:
        interleave (encode Y 0 q.val.1.val.1 q.val.1.val.2).2 q.val.2 from h2 ▸ List.prefix_refl _)
    have hqp := (interleave_prefix_iff q.property.symm p.property.symm).mp
      (show interleave (encode Y 0 q.val.1.val.1 q.val.1.val.2).2 q.val.2 <+:
        interleave (encode Y 0 p.val.1.val.1 p.val.1.val.2).2 p.val.2 from h2.symm ▸ List.prefix_refl _)
    have hr : (encode Y 0 p.val.1.val.1 p.val.1.val.2).2 =
        (encode Y 0 q.val.1.val.1 q.val.1.val.2).2 :=
      List.IsPrefix.eq_of_length_le hpq.1 hqp.1.length_le
    have hp : p.val.1 = q.val.1 := (insertionResidualOrderIso Y).injective
      (Subtype.ext (Prod.ext h1 hr))
    exact Subtype.ext (Prod.ext hp (List.IsPrefix.eq_of_length_le hpq.2 hqp.2.length_le))
  map_rel_iff' := by
    intro p q
    change ((encode Y 0 q.val.1.val.1 q.val.1.val.2).1 <+: (encode Y 0 p.val.1.val.1 p.val.1.val.2).1 ∧
      interleave (encode Y 0 q.val.1.val.1 q.val.1.val.2).2 q.val.2 <+:
        interleave (encode Y 0 p.val.1.val.1 p.val.1.val.2).2 p.val.2) ↔ _
    rw [interleave_prefix_iff q.property.symm p.property.symm]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
    rw [← and_assoc,encode_prefix_iff Y q.val.1.property p.val.1.property 0]
    rfl

private theorem pad_reservoir (s : List Bool) (n : ℕ) (h : s.length ≤ n) :
    ∃ S : List Bool, S.length = n ∧ s <+: S :=
  ⟨s ++ List.replicate (n-s.length) false,by simp; omega,⟨_,rfl⟩⟩

/-- The source domain is genuinely dense in the three independent mask, filler, reservoir streams.
Reservoir padding is untouched by the insertion. -/
theorem sourceConditions_dense (Y : ℕ → Bool) (m f s : List Bool) :
    ∃ p : SourceCondition Y, m <+: p.val.1.val.1 ∧ f <+: p.val.1.val.2 ∧ s <+: p.val.2 := by
  obtain ⟨p,hm,hf⟩ := AdaptiveResidual.sourceConditions_dense m f
  let q := insertionResidualOrderIso Y p
  let r0 := q.val.2 ++ List.replicate (s.length-q.val.2.length) false
  obtain ⟨Q,hw,hr⟩ := targetConditions_dense Y q.val.1 r0
  have hqQ : Q ≤ q := ⟨hw,(show q.val.2 <+: r0 from ⟨_,rfl⟩).trans hr⟩
  have hpQ := (insertionResidualOrderIso Y).symm.monotone hqQ
  change (insertionResidualOrderIso Y).symm Q ≤ (insertionResidualOrderIso Y).symm ((insertionResidualOrderIso Y) p) at hpQ
  rw [OrderIso.symm_apply_apply] at hpQ
  have hn : s.length ≤ Q.val.2.length := by
    have hlen := hr.length_le
    dsimp [r0] at hlen
    simp only [List.length_append,List.length_replicate] at hlen
    omega
  obtain ⟨S,hS,hs⟩ := pad_reservoir s Q.val.2.length hn
  let P := (insertionResidualOrderIso Y).symm Q
  have he : encode Y 0 P.val.1 P.val.2 = Q.val :=
    congrArg Subtype.val ((insertionResidualOrderIso Y).apply_symm_apply Q)
  refine ⟨⟨(P,S),by rw [he]; exact hS⟩,?_,?_,hs⟩
  · exact hm.trans hpQ.1
  · exact hf.trans hpQ.2

/-- The encoded image is dense in two independent target streams (Z,T). The first coordinate is
never replaced by the packed residual context. -/
theorem reservoirOrderEmbedding_dense (Y : ℕ → Bool) (c : PairCylinder) :
    ∃ p : SourceCondition Y, reservoirOrderEmbedding Y p ≤ c := by
  obtain ⟨r0,s0,hbalance,ht⟩ := exists_balanced_interleave_extension c.second
  obtain ⟨Q,hz,hr⟩ := targetConditions_dense Y c.first r0
  have hn : s0.length ≤ Q.val.2.length := hbalance.symm ▸ hr.length_le
  obtain ⟨S,hS,hs⟩ := pad_reservoir s0 Q.val.2.length hn
  let P := (insertionResidualOrderIso Y).symm Q
  have he : encode Y 0 P.val.1 P.val.2 = Q.val :=
    congrArg Subtype.val ((insertionResidualOrderIso Y).apply_symm_apply Q)
  let p : SourceCondition Y := ⟨(P,S),by rw [he]; exact hS⟩
  refine ⟨p,?_,?_⟩
  · change c.first <+: (encode Y 0 P.val.1 P.val.2).1
    rw [he]
    exact hz
  · change c.second <+: interleave (encode Y 0 P.val.1 P.val.2).2 S
    rw [he]
    exact ht.trans ((interleave_prefix_iff hbalance hS.symm).mpr ⟨hr,hs⟩)



end TuringJump.CohenInsertion.Reservoir
