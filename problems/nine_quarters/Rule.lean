import problems.nine_quarters.Frame
import problems.nine_quarters.Definitions

open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace NineQuarters.Rule
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def share (s : Finset (Fin n)) (total : ℚ) (u : Fin n) : ℚ :=
  if u ∈ s then total / s.card else 0

def ts (u : Fin n) := (G.neighborFinset u).filter (fun t => G.degree t = 3)
def lows (u : Fin n) := (G.neighborFinset u).filter (fun x => G.degree x = 4)
def large (u : Fin n) := (G.neighborFinset u).filter (fun y => 6 ≤ G.degree y)
def top (u : Fin n) :=
  (large G u).filter (fun y => ∀ z ∈ large G u, G.degree z ≤ G.degree y)

def Block (S : Finset (Fin n)) : Prop :=
  S.card = 3 ∧ (∀ x ∈ S, G.degree x = 4) ∧
  ∃ a b z, a ≠ b ∧ boundary G S = {a,b,z} ∧
    G.degree a = 5 ∧ G.degree b = 5 ∧ 6 ≤ G.degree z ∧ ts G a = ∅ ∧ ts G b = ∅

def outside (v : Fin n) : Prop :=
  ∀ S, Octa G S → v ∉ S ∪ boundary G S

def zero (u v : Fin n) : ℚ :=
  ∑ S : Finset (Fin n), if u ∈ boundary G S then
    if Octa G S then share S 1 v
    else if Block G S then share S (if G.degree u = 5 then 1/2 else 2) v
    else 0
  else 0

def base (u t : Fin n) : ℚ :=
  if G.Adj t u then
    if 6 ≤ G.degree u then 1
    else if G.degree u = 5 then (if (ts G u).card = 2 then 1/2 else 1)
    else 0
  else 0

def single (u t : Fin n) : ℚ :=
  base G u t + share (top G t) (3 - ∑ w, base G w t) u

def common (y z : Fin n) :=
  (ts G y ∩ ts G z).filter (fun t => (lows G t).Nonempty)

def arm (z t a y : Fin n) : Prop :=
  G.degree t = 3 ∧ G.degree a = 4 ∧ G.degree y = 6 ∧
  G.Adj t z ∧ G.Adj t a ∧ G.Adj t y

def twin (z : Fin n) : Prop :=
  G.degree z = 7 ∧ ∃ t s a b y x, t ≠ s ∧ arm G z t a y ∧ arm G z s b x ∧
    G.Adj y x ∧ G.Adj x a ∧ G.Adj y b ∧
    ∀ r c w, arm G z r c w → r = t ∨ r = s

def lowerBill (y z : Fin n) : ℚ :=
  if G.degree y = 5 then 1
  else if G.degree y = G.degree z ∨ 9 ≤ G.degree y then 2
  else if 9 ≤ G.degree z then 2 - 1 / (common G y z).card
  else if G.degree y = 6 ∧ twin G z then 2
  else if G.degree z = G.degree y + 1 then 3/2
  else 1

def joint (t a y z u v : Fin n) : ℚ :=
  let bill := lowerBill G y z
  let toT := min 2 bill
  if u = y then (if v = t then toT else if v = a then bill - toT else 0)
  else if u = z then (if v = t then 3 - toT else if v = a then 1 - bill + toT else 0)
  else 0

def ordered (y z : Fin n) : Prop :=
  G.degree y < G.degree z ∨ (G.degree y = G.degree z ∧ y < z)

def atT (t u v : Fin n) : ℚ :=
  if lows G t = ∅ then (if v = t then single G u t else 0)
  else ∑ a ∈ lows G t, ∑ y ∈ G.neighborFinset t, ∑ z ∈ G.neighborFinset t,
    if a ≠ y ∧ a ≠ z ∧ ordered G y z then joint G t a y z u v else 0

def one (u v : Fin n) : ℚ :=
  if outside G u ∧ outside G v then
    ∑ t ∈ univ.filter (fun t => G.degree t = 3), atT G t u v
  else 0

def balance1 := after (after (initial G) (zero G)) (one G)

def ordinary (v : Fin n) : Prop :=
  G.degree v = 4 ∧ outside G v ∧ ts G v = ∅ ∧ ∀ S, Block G S → v ∉ S

def payers (v : Fin n) :=
  (G.neighborFinset v).filter fun u => outside G u ∧
    ((G.degree u = 5 ∧ ts G u = ∅) ∨ (6 ≤ G.degree u ∧ 0 < balance1 G u))

def eligible (v : Fin n) := (payers G v).filter (fun u => 6 ≤ G.degree u)

def fullPayer (v u : Fin n) : Prop :=
  payers G v = {u} ∨
    (7 ≤ G.degree u ∧ ∃ q, G.degree q = 5 ∧ payers G v = {u,q} ∧ eligible G q = ∅)

def fullAt (u : Fin n) : Prop :=
  ∃ v, ordinary G v ∧ fullPayer G v u

def gift (u : Fin n) : ℚ :=
  if 9 ≤ G.degree u then 1
  else if G.degree u = 8 then (if (ts G u).Nonempty ∨ fullAt G u then 1/2 else 5/6)
  else if G.degree u = 7 then (if (ts G u).Nonempty ∨ fullAt G u then 1/2 else 2/3)
  else if G.degree u = 6 then 1/2
  else 0

def three (u v : Fin n) : ℚ :=
  if ordinary G v ∧ u ∈ payers G v then
    if ∃ p, fullPayer G v p then (if fullPayer G v u then 1 else 0)
    else
      let P := payers G v
      let total := ∑ w ∈ P, gift G w
      let others := P.filter (fun w => gift G w = 0)
      if 1 ≤ total then gift G u / total
      else gift G u + share (if others = ∅ then P else others) (1 - total) u
  else 0

def balance3 := after (balance1 G) (three G)

def eligibleTop (v : Fin n) :=
  (eligible G v).filter (fun u => ∀ w ∈ eligible G v, G.degree w ≤ G.degree u)

def four (u v : Fin n) : ℚ :=
  if outside G v ∧ G.degree v = 5 ∧ balance3 G v < 0 then
    share (eligibleTop G v) (-balance3 G v) u
  else 0

def finalCharge := after (balance3 G) (four G)

end NineQuarters.Rule
