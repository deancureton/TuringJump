module

public import TuringJump.Coding.Binary.DenseGeneric
public import TuringJump.Cohen.MaskInfinite

/-! Arbitrary dense open requirements lift to the actual even factor of a real. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric

open Forcing CohenInsertion

/-- The finite word visible on the even coordinates. -/
def evenWord (w : List Bool) : List Bool :=
  streamWord (fun i => wordBits w (2*i)) ((w.length+1)/2)

def evenPullback (D : Set (List Bool)) : Set (List Bool) := {w | evenWord w ∈ D}

@[simp] theorem evenWord_length (w : List Bool) :
    (evenWord w).length = (w.length+1)/2 := by simp [evenWord]

private theorem wordBits_prefix {w v : List Bool} (h : w <+: v)
    {i : ℕ} (hi : i < w.length) : wordBits w i = wordBits v i := by
  obtain ⟨r,rfl⟩ := h
  simp [wordBits, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

@[simp] theorem evenWord_getD (w : List Bool) {i : ℕ} (hi : i < (w.length+1)/2) :
    wordBits (evenWord w) i = wordBits w (2*i) := by
  exact streamWord_getD _ hi

theorem evenWord_prefix {w v : List Bool} (h : w <+: v) :
    evenWord w <+: evenWord v := by
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simp only [evenWord_length]; have := h.length_le; omega, ?_⟩
  intro i hi
  have hj : i < (evenWord v).length := by simp only [evenWord_length] at hi ⊢; have := h.length_le; omega
  have hi' : i < (w.length+1)/2 := by simpa using hi
  have hj' : i < (v.length+1)/2 := by simpa using hj
  have he := (evenWord_getD w hi').trans
    ((wordBits_prefix h (by omega)).trans (evenWord_getD v hj').symm)
  simpa only [wordBits, List.getD_eq_getElem _ false hi,
    List.getD_eq_getElem _ false hj] using he

/-- Extend an arbitrary word while prescribing an extension of its even part. -/
theorem exists_evenWord_extension (w q : List Bool) (hq : evenWord w <+: q) :
    ∃ v : List Bool, w <+: v ∧ evenWord v = q := by
  let f : ℕ → Bool := fun j => if j % 2 = 0 then wordBits q (j/2) else wordBits w j
  let v := streamWord f (2*q.length)
  have hlen : (w.length+1)/2 ≤ q.length := by simpa using hq.length_le
  have hv : v.length = 2*q.length := streamWord_length _ _
  have hvbit {j : ℕ} (hj : j < v.length) : wordBits v j = f j :=
    streamWord_getD _ (by simpa [hv] using hj)
  refine ⟨v, ?_, ?_⟩
  · apply List.prefix_iff_getElem.mpr
    refine ⟨by omega, ?_⟩
    intro j hj
    have hjv : j < v.length := by omega
    have he : wordBits w j = wordBits v j := by
      rw [hvbit hjv]
      dsimp [f]
      split_ifs with heven
      · have hjq : j/2 < (evenWord w).length := by simp; omega
        have hh := wordBits_prefix hq hjq
        rw [evenWord_getD w (by simpa using hjq)] at hh
        have hj2 : 2*(j/2) = j := by omega
        simpa only [hj2] using hh
      · rfl
    simpa only [wordBits, List.getD_eq_getElem _ false hj,
      List.getD_eq_getElem _ false hjv] using he
  · apply List.ext_getElem
    · simp [hv]; omega
    · intro i hi hq'
      have hi' : i < (v.length+1)/2 := by simpa using hi
      have hvi : 2*i < v.length := by omega
      have he := (evenWord_getD v hi').trans (hvbit hvi)
      have hf : f (2*i) = wordBits q i := by simp [f]
      rw [hf] at he
      simpa only [wordBits, List.getD_eq_getElem _ false hi,
        List.getD_eq_getElem _ false hq'] using he

theorem evenPullback_dense {D : Set (List Bool)} (hD : Dense D) :
    Dense (evenPullback D) := by
  intro w
  obtain ⟨q,hq,hmem⟩ := hD (evenWord w)
  obtain ⟨v,hv,he⟩ := exists_evenWord_extension w q hq
  exact ⟨v,hv,by simpa [evenPullback,he] using hmem⟩

theorem evenPullback_open {D : Set (List Bool)} (hD : Open D) :
    Open (evenPullback D) := by
  intro w v h hw
  exact hD (evenWord_prefix h) hw

@[simp] theorem evenWord_realPrefix (G : Set ℕ) (k : ℕ) :
    evenWord (realPrefix (setReal G) k) =
      realPrefix (setReal (evenPart G)) ((k+1)/2) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < (k+1)/2 := by simpa using hi
    have h2 : 2*i < k := by omega
    have he := evenWord_getD (realPrefix (setReal G) k) (by simpa using hi')
    simp only [wordBits, List.getD_eq_getElem _ false hi] at he
    simpa [wordBits, realPrefix, List.getD, h2, setReal, evenPart] using he

theorem meets_evenStream {G : Set ℕ} {D : Set (List Bool)}
    (h : Meets G (evenPullback D)) : Meets (evenPart G) D := by
  obtain ⟨k,hk⟩ := h
  exact ⟨(k+1)/2, by simpa [evenPullback] using hk⟩


/-- The finite word visible on the odd coordinates. -/
def oddWord (w : List Bool) : List Bool :=
  streamWord (fun i => wordBits w (2*i+1)) (w.length/2)

def oddPullback (D : Set (List Bool)) : Set (List Bool) := {w | oddWord w ∈ D}

@[simp] theorem oddWord_length (w : List Bool) :
    (oddWord w).length = w.length/2 := by simp [oddWord]

@[simp] theorem oddWord_getD (w : List Bool) {i : ℕ} (hi : i < w.length/2) :
    wordBits (oddWord w) i = wordBits w (2*i+1) := by
  exact streamWord_getD _ hi

theorem oddWord_prefix {w v : List Bool} (h : w <+: v) :
    oddWord w <+: oddWord v := by
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simp only [oddWord_length]; have := h.length_le; omega, ?_⟩
  intro i hi
  have hj : i < (oddWord v).length := by simp only [oddWord_length] at hi ⊢; have := h.length_le; omega
  have hi' : i < w.length/2 := by simpa using hi
  have hj' : i < v.length/2 := by simpa using hj
  have he := (oddWord_getD w hi').trans
    ((wordBits_prefix h (by omega)).trans (oddWord_getD v hj').symm)
  simpa only [wordBits, List.getD_eq_getElem _ false hi,
    List.getD_eq_getElem _ false hj] using he

/-- Extend an arbitrary word while prescribing an extension of its odd part. -/
theorem exists_oddWord_extension (w q : List Bool) (hq : oddWord w <+: q) :
    ∃ v : List Bool, w <+: v ∧ oddWord v = q := by
  let f : ℕ → Bool := fun j => if j % 2 = 1 then wordBits q (j/2) else wordBits w j
  let v := streamWord f (2*q.length+1)
  have hlen : w.length/2 ≤ q.length := by simpa using hq.length_le
  have hv : v.length = 2*q.length+1 := streamWord_length _ _
  have hvbit {j : ℕ} (hj : j < v.length) : wordBits v j = f j :=
    streamWord_getD _ (by simpa [hv] using hj)
  refine ⟨v, ?_, ?_⟩
  · apply List.prefix_iff_getElem.mpr
    refine ⟨by omega, ?_⟩
    intro j hj
    have hjv : j < v.length := by omega
    have he : wordBits w j = wordBits v j := by
      rw [hvbit hjv]
      dsimp [f]
      split_ifs with hodd
      · have hjq : j/2 < (oddWord w).length := by simp; omega
        have hh := wordBits_prefix hq hjq
        rw [oddWord_getD w (by simpa using hjq)] at hh
        have hj2 : 2*(j/2)+1 = j := by omega
        simpa only [hj2] using hh
      · rfl
    simpa only [wordBits, List.getD_eq_getElem _ false hj,
      List.getD_eq_getElem _ false hjv] using he
  · apply List.ext_getElem
    · simp [hv]; omega
    · intro i hi hq'
      have hi' : i < v.length/2 := by simpa using hi
      have hvi : 2*i+1 < v.length := by omega
      have he := (oddWord_getD v hi').trans (hvbit hvi)
      have hf : f (2*i+1) = wordBits q i := by
        have hd : (2*i+1)/2 = i := by omega
        simp [f, hd]
      rw [hf] at he
      simpa only [wordBits, List.getD_eq_getElem _ false hi,
        List.getD_eq_getElem _ false hq'] using he

theorem oddPullback_dense {D : Set (List Bool)} (hD : Dense D) :
    Dense (oddPullback D) := by
  intro w
  obtain ⟨q,hq,hmem⟩ := hD (oddWord w)
  obtain ⟨v,hv,he⟩ := exists_oddWord_extension w q hq
  exact ⟨v,hv,by simpa [oddPullback,he] using hmem⟩

theorem oddPullback_open {D : Set (List Bool)} (hD : Open D) :
    Open (oddPullback D) := by
  intro w v h hw
  exact hD (oddWord_prefix h) hw

@[simp] theorem oddWord_realPrefix (G : Set ℕ) (k : ℕ) :
    oddWord (realPrefix (setReal G) k) =
      realPrefix (setReal (oddPart G)) (k/2) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < k/2 := by simpa using hi
    have h2 : 2*i+1 < k := by omega
    have he := oddWord_getD (realPrefix (setReal G) k) (by simpa using hi')
    simp only [wordBits, List.getD_eq_getElem _ false hi] at he
    simpa [wordBits, realPrefix, List.getD, h2, setReal, oddPart] using he

theorem meets_oddStream {G : Set ℕ} {D : Set (List Bool)}
    (h : Meets G (oddPullback D)) : Meets (oddPart G) D := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k/2, by simpa [oddPullback] using hk⟩


end TuringJump.Coding.BinaryGeneric
