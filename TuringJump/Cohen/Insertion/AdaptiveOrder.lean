module

public import TuringJump.Cohen.Insertion.AdaptiveResidual

/-! The deterministic residual codec gives an actual order isomorphism for an arbitrary fixed old
source. This finite result does not assert infinite generic filter, forcing-name, or
canonical-graph transport. -/

@[expose] public section
namespace TuringJump.CohenInsertion.AdaptiveResidual

/-- Extending legal source data extends both actual encoded words. -/
theorem encode_prefix_of_source_prefix (Y : ℕ → Bool)
    {m f M F : List Bool} (h : Legal m f) (H : Legal M F)
    (hm : m <+: M) (hf : f <+: F) (k : ℕ) :
    (encode Y k m f).1 <+: (encode Y k M F).1 ∧
      (encode Y k m f).2 <+: (encode Y k M F).2 := by
  induction m generalizing f M F k with
  | nil => exact ⟨List.nil_prefix,List.nil_prefix⟩
  | cons b m ih =>
    cases M with
    | nil => simp at hm
    | cons c M =>
      obtain ⟨hbc,hmTail⟩ := List.cons_prefix_cons.mp hm
      subst c
      cases b with
      | true =>
        have ht : Legal m f := h
        have HT : Legal M F := H
        obtain ⟨hw,hr⟩ := ih ht HT hmTail hf (k+1)
        exact ⟨List.cons_prefix_cons.mpr ⟨rfl,hw⟩,List.cons_prefix_cons.mpr ⟨rfl,hr⟩⟩
      | false =>
        cases f with
        | nil => simp [Legal,zeros] at h
        | cons a f =>
          cases F with
          | nil => simp at hf
          | cons c F =>
            obtain ⟨hac,hfTail⟩ := List.cons_prefix_cons.mp hf
            subst c
            have ht : Legal m f := Nat.succ.inj h
            have HT : Legal M F := Nat.succ.inj H
            obtain ⟨hw,hr⟩ := ih ht HT hmTail hfTail k
            refine ⟨List.cons_prefix_cons.mpr ⟨rfl,hw⟩,?_⟩
            by_cases ha : a = Y k
            · simpa only [encode,ha,ite_true] using List.cons_prefix_cons.mpr (And.intro rfl hr)
            · simpa only [encode,ha,ite_false] using hr

/-- Prefixes of both encoded words determine prefixes of both original source words. Eligible
output positions force residual bits to agree with the mask. -/
theorem source_prefix_of_encode_prefix (Y : ℕ → Bool)
    {m f M F : List Bool} (h : Legal m f) (H : Legal M F) (k : ℕ)
    (hw : (encode Y k m f).1 <+: (encode Y k M F).1)
    (hr : (encode Y k m f).2 <+: (encode Y k M F).2) : m <+: M ∧ f <+: F := by
  induction m generalizing f M F k with
  | nil =>
    have hf : f = [] := List.length_eq_zero_iff.mp h
    subst f
    exact ⟨List.nil_prefix,List.nil_prefix⟩
  | cons b m ih =>
    cases M with
    | nil =>
      cases b with
      | true => simp [encode] at hw
      | false =>
        cases f with
        | nil => simp [Legal,zeros] at h
        | cons a f => simp [encode] at hw
    | cons c M =>
      cases b with
      | true =>
        have ht : Legal m f := h
        cases c with
        | true =>
          have HT : Legal M F := H
          obtain ⟨_,hwTail⟩ := List.cons_prefix_cons.mp hw
          obtain ⟨_,hrTail⟩ := List.cons_prefix_cons.mp hr
          obtain ⟨hm,hf⟩ := ih ht HT (k+1) hwTail hrTail
          exact ⟨List.cons_prefix_cons.mpr ⟨rfl,hm⟩,hf⟩
        | false =>
          cases F with
          | nil => simp [Legal,zeros] at H
          | cons a F =>
            have he : Y k = a := (List.cons_prefix_cons.mp hw).1
            have ha : a = Y k := he.symm
            simp only [encode,ha,ite_true] at hr
            have := (List.cons_prefix_cons.mp hr).1
            contradiction
      | false =>
        cases f with
        | nil => simp [Legal,zeros] at h
        | cons a f =>
          have ht : Legal m f := Nat.succ.inj h
          cases c with
          | true =>
            have ha : a = Y k := (List.cons_prefix_cons.mp hw).1
            simp only [encode,ha,ite_true] at hr
            have := (List.cons_prefix_cons.mp hr).1
            contradiction
          | false =>
            cases F with
            | nil => simp [Legal,zeros] at H
            | cons d F =>
              have had : a = d := (List.cons_prefix_cons.mp hw).1
              subst d
              have HT : Legal M F := Nat.succ.inj H
              have hwTail := (List.cons_prefix_cons.mp hw).2
              have hrTail : (encode Y k m f).2 <+: (encode Y k M F).2 := by
                by_cases ha : a = Y k
                · simp only [encode,ha,ite_true] at hr
                  exact (List.cons_prefix_cons.mp hr).2
                · simpa only [encode,ha,ite_false] using hr
              obtain ⟨hm,hf⟩ := ih ht HT k hwTail hrTail
              exact ⟨List.cons_prefix_cons.mpr ⟨rfl,hm⟩,List.cons_prefix_cons.mpr ⟨rfl,hf⟩⟩

/-- The actual finite residual codec preserves and reflects source extension. -/
theorem encode_prefix_iff (Y : ℕ → Bool) {m f M F : List Bool}
    (h : Legal m f) (H : Legal M F) (k : ℕ) :
    ((encode Y k m f).1 <+: (encode Y k M F).1 ∧
      (encode Y k m f).2 <+: (encode Y k M F).2) ↔ m <+: M ∧ f <+: F :=
  ⟨fun he => source_prefix_of_encode_prefix Y h H k he.1 he.2,
    fun he => encode_prefix_of_source_prefix Y h H he.1 he.2 k⟩

/-- Encode actual legal source data as a fully consumed target cylinder. -/
def encodeCondition (Y : ℕ → Bool) (p : SourceCondition) : TargetCondition Y :=
  ⟨encode Y 0 p.val.1 p.val.2,p.val.1,p.val.2,decode_encode Y _ _ p.property 0⟩

/-- The inverse is the actual deterministic decoder result, not a chosen
preimage with an invertibility field. -/
def decodedTarget (Y : ℕ → Bool) (q : TargetCondition Y) :
    List Bool × List Bool × List Bool :=
  (decode Y 0 q.val.1 q.val.2).get (by
    obtain ⟨m,f,h⟩ := q.property
    rw [h]
    rfl)

private theorem decodedTarget_of_decode (Y : ℕ → Bool) (q : TargetCondition Y)
    (m f : List Bool) (h : decode Y 0 q.val.1 q.val.2 = some (m,f,[])) :
    decodedTarget Y q = (m,f,[]) :=
  Option.get_of_eq_some _ h

/-- Deterministically decode a fully consumed target condition. Legality is
derived from the checked finite decoder specification. -/
def decodeCondition (Y : ℕ → Bool) (q : TargetCondition Y) : SourceCondition :=
  ⟨((decodedTarget Y q).1,(decodedTarget Y q).2.1),by
    obtain ⟨m,f,h⟩ := q.property
    rw [decodedTarget_of_decode Y q m f h]
    exact (encode_decode Y _ _ 0 m f h).1⟩

private theorem decodeCondition_of_decode (Y : ℕ → Bool) (q : TargetCondition Y)
    (m f : List Bool) (h : decode Y 0 q.val.1 q.val.2 = some (m,f,[])) :
    (decodeCondition Y q).val = (m,f) := by
  change ((decodedTarget Y q).1,(decodedTarget Y q).2.1) = (m,f)
  rw [decodedTarget_of_decode Y q m f h]

/-- An actual finite order isomorphism for insertion over any fixed source Y. The adaptive
residual records precisely the genuine binary mask choices. All finite inverse and order laws are
proved from the deterministic codec. -/
def insertionResidualOrderIso (Y : ℕ → Bool) : SourceCondition ≃o TargetCondition Y where
  toFun := encodeCondition Y
  invFun := decodeCondition Y
  left_inv p := by
    apply Subtype.ext
    exact decodeCondition_of_decode Y (encodeCondition Y p) p.val.1 p.val.2
      (decode_encode Y _ _ p.property 0)
  right_inv q := by
    apply Subtype.ext
    obtain ⟨m,f,h⟩ := q.property
    change encode Y 0 (decodeCondition Y q).val.1 (decodeCondition Y q).val.2 = q.val
    rw [decodeCondition_of_decode Y q m f h]
    exact (encode_decode Y _ _ 0 m f h).2
  map_rel_iff' := by
    intro p q
    exact encode_prefix_iff Y q.property p.property 0


end TuringJump.CohenInsertion.AdaptiveResidual
