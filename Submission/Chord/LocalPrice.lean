/- Modified for the row-specific search. See SEARCH.md. -/
/- Local geometric certificate for the revised prices. -/
import Submission.Chord.Dimension
import Submission.Chord.Expand
import Submission.Chord.Cones
namespace Boost.Chord.Mirror
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
def newDims : Rates := ⟨48496810479900004911604560122803242293810716433235326746423883951684706074515898645748238271,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,64930437807902667833666181458567888013692955582751005049734296260783098171627819532363259259,26679222506851394508626145717731970432001336170316200239096371108874154653732292438724229883,20419076939882174833533485873078866263278783200074962705574915056959495504298454631172037640,69334489703885800076232016579888859373948743003236830008763934092484083240060194914100948397,140263784860216345054946695444860696526764898836397625077887265399366303397720140474094451671,89753566643767974909765502452967725637227526203311792714338849149443578744358649545272986037,161406093943930310921143832595236252088688930242591817353075412826145450584808279752759626451⟩
theorem newSound : Sound newDims := by constructor <;> decide
def central : Cell := ⟨91320000,130460000,10250000,14660000⟩
private theorem cert00 : cone newDims 0 ⟨130455442,12816080,100000000⟩ ⟨125455442,12816080,125000000⟩ ⟨1,0,0⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert01 : cone newDims 0 ⟨125455442,12816080,125000000⟩ ⟨1,0,0⟩ ⟨1,0,1⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert10 : cone newDims 0 ⟨125455442,12816080,125000000⟩ ⟨100455442,12816080,110000000⟩ ⟨1,0,1⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert11 : cone newDims 0 ⟨100455442,12816080,110000000⟩ ⟨1,0,1⟩ ⟨0,0,1⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert20 : cone newDims 0 ⟨100455442,12816080,110000000⟩ ⟨100455442,15416080,105200000⟩ ⟨0,0,1⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert21 : cone newDims 0 ⟨100455442,15416080,105200000⟩ ⟨0,0,1⟩ ⟨0,1,2⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert30 : cone newDims 0 ⟨100455442,15416080,105200000⟩ ⟨100455442,14653580,100000000⟩ ⟨0,1,2⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert31 : cone newDims 0 ⟨100455442,14653580,100000000⟩ ⟨0,1,2⟩ ⟨0,1,0⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert40 : cone newDims 0 ⟨100455442,14653580,100000000⟩ ⟨104130442,14653580,100000000⟩ ⟨0,1,0⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert41 : cone newDims 0 ⟨104130442,14653580,100000000⟩ ⟨0,1,0⟩ ⟨2,1,0⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert50 : cone newDims 0 ⟨104130442,14653580,100000000⟩ ⟨130455442,12816080,100000000⟩ ⟨2,1,0⟩ :=
  Expand.cone_of (by decide +kernel)
private theorem cert51 : cone newDims 0 ⟨130455442,12816080,100000000⟩ ⟨2,1,0⟩ ⟨1,0,0⟩ :=
  Expand.cone_of (by decide +kernel)
theorem outside : Beyond newDims 0 central :=
  (cones (o := originRay) (by decide) (by decide) (by decide)).2 ⟨
    ⟨30000000,25000000,by decide,by decide,by decide,by decide,by decide,cert00,cert01⟩,
    ⟨25000000,10000000,by decide,by decide,by decide,by decide,by decide,cert10,cert11⟩,
    ⟨10000000,2600000,by decide,by decide,by decide,by decide,by decide,cert20,cert21⟩,
    ⟨2600000,1837500,by decide,by decide,by decide,by decide,by decide,cert30,cert31⟩,
    ⟨1837500,1837500,by decide,by decide,by decide,by decide,by decide,cert40,cert41⟩,
    ⟨1837500,30000000,by decide,by decide,by decide,by decide,by decide,cert50,cert51⟩⟩
#print axioms outside
end Boost.Chord.Mirror
