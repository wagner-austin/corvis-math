import problems.erdos_112.SparseStatement
import problems.erdos_112.FinalStatement

namespace Ramsey112

structure SmallGraphs : Prop where
  none23 : NoGraph 23 4
  seven : NoSeven
  least21 : Least 21 4 77
  least20 : Least 20 4 68
  least10 : Least 10 3 14
  least11 : Least 11 3 19
  least12 : Least 12 3 26
  least13 : Least 13 3 33
  least14 : Least 14 3 42
  low : SparseLow
  six : SparseSix
  core : SparseCore

end Ramsey112
