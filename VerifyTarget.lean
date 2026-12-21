import Submission

example : EndStatement.ThreeSum.SolvedInTime
    ((7531388806440092185778196555765646833421 : Rat) / 4140424313277722594926116369851841948924) :=
  Race.bound

example : (7531388806440092185778196555765646833421 : Rat) / 4140424313277722594926116369851841948924 <
    (181898961 : Rat)/100000000 := Race.belowTarget

#check Race.bound
#check Race.belowTarget
#print axioms Race.bound
#print axioms Race.belowTarget
