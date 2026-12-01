module

public import TuringJump.Cohen.Insertion.Reservoir

/-! Literal triple codes for the reservoir source. The canonical guard rejects
all default-decoder junk. The length guard uses the actual fixed-oracle codec. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.CohenInsertion.Reservoir
open AdaptiveResidual

abbrev WordTriple := (List Bool × List Bool) × List Bool

def sourceTripleCode (p : WordTriple) : ℕ :=
  Nat.pair (wordPairCode p.1) (Encodable.encode p.2)

def readSourceTriple (n : ℕ) : WordTriple :=
  (readWordPair n.unpair.1,
    (Encodable.decode (α := List Bool) n.unpair.2).getD [])

theorem primrec_sourceTripleCode : Primrec sourceTripleCode :=
  Primrec₂.natPair.comp (primrec_wordPairCode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd)

theorem primrec_readSourceTriple : Primrec readSourceTriple :=
  (primrec_readWordPair.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const []))

@[simp] theorem readSourceTriple_sourceTripleCode (p : WordTriple) :
    readSourceTriple (sourceTripleCode p) = p := by
  simp [readSourceTriple, sourceTripleCode]


def CanonicalTripleCode (n : ℕ) : Prop := sourceTripleCode (readSourceTriple n) = n

instance : DecidablePred CanonicalTripleCode := fun _ => inferInstanceAs (Decidable (_ = _))

theorem primrec_canonicalTripleCode : PrimrecPred CanonicalTripleCode :=
  Primrec.eq.comp (primrec_sourceTripleCode.comp primrec_readSourceTriple) Primrec.id

/-- Exact source domain, with no balance restriction on the mask and filler. -/
def ValidSourceCode (Y : ℕ → Bool) (n : ℕ) : Prop :=
  CanonicalTripleCode n ∧ Legal (readSourceTriple n).1.1 (readSourceTriple n).1.2 ∧
    (readSourceTriple n).2.length =
      (encode Y 0 (readSourceTriple n).1.1 (readSourceTriple n).1.2).2.length

instance (Y : ℕ → Bool) : DecidablePred (ValidSourceCode Y) := fun n =>
  inferInstanceAs (Decidable (CanonicalTripleCode n ∧
    (readSourceTriple n).1.2.length = zeros (readSourceTriple n).1.1 ∧
    (readSourceTriple n).2.length =
      (encode Y 0 (readSourceTriple n).1.1 (readSourceTriple n).1.2).2.length))

@[simp] theorem validSourceCode_sourceTripleCode (Y : ℕ → Bool) (m f s : List Bool) :
    ValidSourceCode Y (sourceTripleCode ((m,f),s)) ↔
      Legal m f ∧ s.length = (encode Y 0 m f).2.length := by
  simp [ValidSourceCode, CanonicalTripleCode]


/-- The actual encoded output and residual, uniformly from the literal triple. -/
theorem computableIn_encode_readSourceTriple {O : Set (ℕ →. ℕ)} {Y : ℕ → Bool}
    (hY : ComputableIn O Y) :
    ComputableIn O (fun n : ℕ =>
      encode Y 0 (readSourceTriple n).1.1 (readSourceTriple n).1.2) :=
  computableIn_comp_general (computableIn_encode hY)
    ((Primrec.const (0 : ℕ)).pair
      (Primrec.fst.comp primrec_readSourceTriple)).computableIn

theorem computableIn_validSourceCode {O : Set (ℕ →. ℕ)} {Y : ℕ → Bool}
    (hY : ComputableIn O Y) :
    ComputableIn O (fun n => decide (ValidSourceCode Y n)) := by
  let : DecidablePred (fun n => Legal (readSourceTriple n).1.1 (readSourceTriple n).1.2) :=
    fun n => inferInstanceAs (Decidable ((readSourceTriple n).1.2.length = zeros (readSourceTriple n).1.1))
  have he := computableIn_encode_readSourceTriple hY
  have hr := computableIn_comp_general
    (Primrec.list_length.comp Primrec.snd).computableIn he
  have hs : Primrec (fun n => (readSourceTriple n).2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp primrec_readSourceTriple)
  have hEq := computableIn_comp_general Primrec.eq.decide.computableIn
    (computableIn_pair_general hs.computableIn hr)
  have hl : PrimrecPred (fun n => Legal (readSourceTriple n).1.1 (readSourceTriple n).1.2) :=
    Primrec.eq.comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp primrec_readSourceTriple)))
      (primrec_zeros.comp (Primrec.fst.comp (Primrec.fst.comp primrec_readSourceTriple)))
  have hTail := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hl.decide.computableIn hEq)
  have h := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general primrec_canonicalTripleCode.decide.computableIn hTail)
  apply h.of_eq
  intro n
  simp only [Part.some_inj]
  apply Bool.eq_iff_iff.mpr
  simp [ValidSourceCode, Bool.and_eq_true]

def sourceDomain (X : Set ℕ) : Set ℕ := {n | ValidSourceCode (setReal X) n}

theorem sourceDomain_reducible (X : Set ℕ) : SetReducible (sourceDomain X) X := by
  classical
  have h := computableIn_comp_general
    (Primrec.dom_bool (fun b => if b then (1 : ℕ) else 0)).computableIn
    (computableIn_validSourceCode (computableIn_bits (SetReducible.refl X)))
  change ComputableIn {oracle X} (characteristic (sourceDomain X))
  apply h.of_eq
  intro n
  simp only [Part.some_inj]
  by_cases hn : ValidSourceCode (setReal X) n <;> simp [characteristic,sourceDomain,hn]

/-- A finite accumulator implementation of the actual total interleaver. -/
def interleaveStep (p : (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.1.1 = [] then ([],p.2 :: p.1.2)
  else (p.1.1.tail,p.1.1.headI :: p.2 :: p.1.2)

theorem primrec_interleaveStep : Primrec interleaveStep := by
  have hs : Primrec (fun p : (List Bool × List Bool) × Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : (List Bool × List Bool) × Bool => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hc := Primrec.list_cons.comp Primrec.snd ha
  exact Primrec.ite (Primrec.eq.comp hs (Primrec.const []))
    ((Primrec.const []).pair hc)
    ((Primrec.list_tail.comp hs).pair
      (Primrec.list_cons.comp (Primrec.list_headI.comp hs) hc))

theorem interleave_foldl (r s a : List Bool) :
    let q := r.foldl (fun q b => interleaveStep (q,b)) (s,a)
    q.2.reverse ++ q.1 = a.reverse ++ interleave r s := by
  have hnil (r : List Bool) : interleave r [] = r := by cases r <;> rfl
  induction r generalizing s a with
  | nil => simp [interleave]
  | cons b r ih =>
    cases s with
    | nil => simpa [List.foldl_cons,interleaveStep,interleave,List.reverse_cons,
        List.append_assoc,hnil] using ih [] (b::a)
    | cons c s => simpa [List.foldl_cons,interleaveStep,interleave,List.reverse_cons,
        List.append_assoc] using ih s (c::b::a)

/-- The actual interleaver is primitive recursive on all inputs, including
its original defaults on unbalanced words. -/
theorem primrec_interleave : Primrec₂ interleave := by
  have hf : Primrec (fun p : List Bool × List Bool =>
      p.1.foldl (fun q b => interleaveStep (q,b)) (p.2,[])) :=
    Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const []))
      (primrec_interleaveStep.comp Primrec.snd).to₂
  have h := Primrec.list_append.comp
    (Primrec.list_reverse.comp (Primrec.snd.comp hf)) (Primrec.fst.comp hf)
  apply h.to₂.of_eq
  intro r s
  simpa using interleave_foldl r s []

/-- Literal forward code: designated output first, packed residual/reservoir second. -/
def forwardCode (Y : ℕ → Bool) (n : ℕ) : ℕ :=
  let p := readSourceTriple n
  let q := encode Y 0 p.1.1 p.1.2
  wordPairCode (q.1,interleave q.2 p.2)


theorem computableIn_forwardCode {O : Set (ℕ →. ℕ)} {Y : ℕ → Bool}
    (hY : ComputableIn O Y) : ComputableIn O (forwardCode Y) := by
  have he := computableIn_encode_readSourceTriple hY
  have ho := computableIn_comp_general Primrec.fst.computableIn he
  have hr := computableIn_comp_general Primrec.snd.computableIn he
  have hs := (Primrec.snd.comp primrec_readSourceTriple).computableIn (O := O)
  have ht := computableIn_comp_general primrec_interleave.computableIn
    (computableIn_pair_general hr hs)
  change ComputableIn O (fun n => wordPairCode
    ((encode Y 0 (readSourceTriple n).1.1 (readSourceTriple n).1.2).1,
      interleave (encode Y 0 (readSourceTriple n).1.1 (readSourceTriple n).1.2).2
        (readSourceTriple n).2))
  exact computableIn_comp_general primrec_wordPairCode.computableIn
    (computableIn_pair_general ho ht)

def forwardGraph (X : Set ℕ) : Set ℕ := {n |
  ValidSourceCode (setReal X) n.unpair.1 ∧ n.unpair.2 = forwardCode (setReal X) n.unpair.1}

def sourceIdentityGraph (X : Set ℕ) : Set ℕ := {n |
  ValidSourceCode (setReal X) n.unpair.1 ∧ n.unpair.2 = n.unpair.1}

/-- The entire guarded graph is one actual computation from the old real. -/
theorem forwardGraph_reducible (X : Set ℕ) : SetReducible (forwardGraph X) X := by
  classical
  have hY := computableIn_bits (SetReducible.refl X)
  have hv := computableIn_comp_general (computableIn_validSourceCode hY)
    (Primrec.fst.comp Primrec.unpair).computableIn
  have hf := computableIn_comp_general (computableIn_forwardCode hY)
    (Primrec.fst.comp Primrec.unpair).computableIn
  have he := computableIn_comp_general Primrec.eq.decide.computableIn
    (computableIn_pair_general (Primrec.snd.comp Primrec.unpair).computableIn hf)
  have ha := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hv he)
  have hn := computableIn_comp_general
    (Primrec.dom_bool (fun b => if b then (1 : ℕ) else 0)).computableIn ha
  change ComputableIn {oracle X} (characteristic (forwardGraph X))
  apply hn.of_eq
  intro n
  simp only [Part.some_inj]
  simp [characteristic,forwardGraph,Bool.and_eq_true]

theorem sourceIdentityGraph_reducible (X : Set ℕ) :
    SetReducible (sourceIdentityGraph X) X := by
  classical
  have hv := computableIn_comp_general
    (computableIn_validSourceCode (computableIn_bits (SetReducible.refl X)))
    (Primrec.fst.comp Primrec.unpair).computableIn
  have he := (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.fst.comp Primrec.unpair)).decide.computableIn (O := {oracle X})
  have ha := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hv he)
  have hn := computableIn_comp_general
    (Primrec.dom_bool (fun b => if b then (1 : ℕ) else 0)).computableIn ha
  change ComputableIn {oracle X} (characteristic (sourceIdentityGraph X))
  apply hn.of_eq
  intro n
  simp only [Part.some_inj]
  simp [characteristic,sourceIdentityGraph,Bool.and_eq_true]


end TuringJump.CohenInsertion.Reservoir
