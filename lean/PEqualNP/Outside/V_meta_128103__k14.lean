import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128103__k14
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+512,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
abbrev LA:=@LevelN_append
set_option maxRecDepth 20000 in
def g_bank:List (List Nat):=[[0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0x5050f0f05050f0f0,0x5050505050505050,0x3030303030303030,0xaaaa0000aaaa,0xffaaff00ffaaff00,0xf000f000f000f0,0xeaeac0c0eaeac0c0,0xffa0ffa0ffa0ffa0,0xaaaaaaaa,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a0,0xf0a0f0a0f0a0f0a0,0x4444cccc4444cccc],[0xffffffffcccccccc,0x4040c0c04040c0c0,0xeaeaeaeaeaeaeaea,0xaaaaaaaa00000000,0xaa00aa00aa00aa,0x4444444444444444,0xffffffff44444444,0xffff0000,0xeeeecccceeeecccc,0xffffffffaaaaaaaa,0xffc0ffc0ffc0ffc0,0xffff000000000000,0xfcfcfcfcfcfcfcfc,0xcc88cc88cc88cc88,0x5500ffaa5500ffaa,0xffaa0000ffaa0000],[0x50005000500050,0xf030f030f030f030,0xeeeeeeeeeeeeeeee,0xffffffffc0c0c0c0,0xffaaffaa,0x5555000055550000,0xcccccccc,0xff30ff30ff30ff30,0xffeaffc0ffeaffc0,0xffffffffff00ff00,0xf0f0f0f0c0c0c0c0,0xaaeeaaeeaaeeaaee,0x5555555500000000,0x4040404040404040,0xffffffff4444cccc,0x1010303010103030],[0xc000c000c000c0,0xbaba3030baba3030,0xafaf0000afaf0000,0xffffffff4040c0c0,0xf050f050f050f050,0xf0f0f0f0,0xffccffccffccffcc,0xff00ff00cc00cc,0xffaa0000ffaa,0xe0e0e0e0e0e0e0e0,0xff50ff50ff50ff50,0xcc80cc80cc80cc80,0xe0e0c0c0e0e0c0c0,0xaaee00ccaaee00cc,0x3f2a3f2a3f2a3f2a,0xee00ee00ee00ee],[0xea00ea00ea00ea,0x44004400440044,0x8888888888888888,0xfafaf0f0fafaf0f0,0x3333333300000000,0xffffff00ffffff00,0xffffffff5500ffaa,0xffffffff40404040,0xbbbbbbbb00000000,0xf0f0f0f0a0a0a0a0,0xaaaaaaaa0000aaaa,0xffffffffffaaffaa,0xf0f0f0f000000000,0xfc00fc00fc00fc00,0xcc00cc00cc00cc00,0xff00ff00000000],[0xff000000ff00,0x5500ff005500ff00,0x5555555544444444,0xffff0000aaaa0000,0x3322332233223322,0xffaaffaa00000000,0xaaaaaaaaaaaa,0xff50fff0ff50fff0,0xfff0fff0ff00ff00,0xeaea0000eaea0000,0xff00ff00ffaaffaa,0x3300330033003300,0x5000f0005000f0,0x2222222222222222,0xaaaa0000ffff0000,0xffffffff50505050],[0xfffff0f0fffff0f0,0xcccccccc00000000,0x3070307030703070,0xea00c000ea00c0,0x4400cc004400cc,0xffffffffaaaa0000,0xb0b03030b0b03030,0xfff0fff0ffa0ffa0,0xfff0fff0fff0fff0,0x2a2a2a2a2a2a2a2a,0x4c004c004c004c,0x5510ff305510ff30,0xffffffff00cc00cc,0xeaeaeaea,0xffeeffeeffeeffee,0xf000f000f000f00],[0xeeeeeeee,0xbbbb333300000000,0x5555555540404040,0x5010f0305010f030,0xbbbb0000bbbb0000,0xff000000ff0000,0xfff0fff0ffc0ffc0,0xaaea00c0aaea00c0,0xeeee4444eeee4444,0xaafa0050aafa0050,0x4444eeee4444eeee,0xffeaffeaffeaffea,0xffffffff00440044,0xffff5050ffff5050,0xcccc0000cccc,0xff10ff30ff10ff30],[0xeaea4040eaea4040,0xf0f0f0f0f0a0f0a0,0xff00ff00c000c0,0xb0b0b0b0b0b0b0b0,0x3f3f3f3f00000000,0x5555ffff0000aaaa,0xaaeaaaeaaaeaaaea,0xa0e0a0e0a0e0a0e0,0xffe0ffe0ffe0ffe0,0xc0d0c0d0c0d0c0d0,0xffbaff30ffbaff30,0xf010f030f010f030,0x7070707070707070,0xaaee0044aaee0044,0xc0c0c0c0eaeaeaea,0xf0f0f0f040404040],[0xbabababababababa,0x5f005f005f005f00,0xf0f0f0f050505050,0xffff3300ffff3300,0x5555ffff4444cccc,0x2aa02aa02aa02aa,0xf0f00000f0f00000,0x5555ffff5500ffaa,0xd0d0d0d0d0d0d0d0,0xffffffff004400cc,0xc0eac0eac0eac0ea,0xc0c0c0c0,0xf0f0f0f00000f0f0,0xafafafaf00000000,0xff00ff00aa00aa,0xfcfc0000fcfc],[0xfc00fc00fc00fc,0xfcf0fcf0fcf0fcf0,0xbabababa,0xffe0ffc0ffe0ffc0,0x4040eaea4040eaea,0xffaaffaaff00ff00,0xff33ff33ff00ff00,0x5555ffff00000000,0xff55ff55ff00ff00,0xbbbbbbbbaaaaaaaa,0xaaee0000aaee0000,0xcf8acf8acf8acf8a,0xf0b0f0b0f0b0f0b0,0xee00cc00ee00cc,0x4040cccc4040cccc,0xeaeaeaeac0c0c0c0],[0xf000f000c000c0,0xff88ff88ff88ff88,0xaaffaaffaaaaaaaa,0x5f5f5f005f5f5f00,0xffff5f00ffff5f00,0xecececececececec,0xeaaac080eaaac080,0x5000f0a05000f0a0,0xcc8ccc8ccc8ccc8c,0xaaff005500000000,0x5510551055105510,0xffffffffa0a0a0a0,0xc0ffc0ffc0c0c0c0,0xcccc0000cccc0000,0xcc44cc44cc44cc44,0x3333000033330000],[0xff40ffc0ff40ffc0,0x4c4c4c4c4c4c4c4c,0xffffffffeaeaeaea,0xeaea0000eaea,0xaaaaaaaa80808080,0xf000f000f030f030,0xf0f0f0f0f000f000,0xffff4444ffff4444,0x1010101010101010,0x8c8c8c8c8c8c8c8c,0xff33ff3300000000,0x55005500000000,0xffeeffee,0x4000c0004000c0,0xa0eca0eca0eca0ec,0xff00ff00fff0fff0],[0xeaeac0c0,0xff22ff22ff22ff22,0xffffffff30303030,0xd5d5d5d5c0c0c0c0,0x5555555555005500,0x3f3f00003f3f0000,0x50505050,0xff003300ff003300,0xbaba3030,0x3320332033203320,0xffa0ffa0,0xff40ff40ff40ff40,0xefefccccefefcccc,0xf0b0f030f0b0f030,0xffaaffaac080c080,0xffeeffccffeeffcc],[0xf0f0f0f000500050,0xbfbf3f3f00000000,0xcc00ccaaeeaaee,0xffff0000aaaa,0xffffc0c0c0c0c0c0,0xff00ff00440044,0x50505050f0f0f0f0,0xa0a0a0a0f0f0f0f0,0xcc88cc88ffaaffaa,0xbabababa00000000,0xf0c0f0c0f0c0f0c0,0xc0c0c0c0f0f0f0f0,0xaa22aa22aa22aa22,0x22aa22aa22aa22aa,0xffb0ffb0ffa0ffa0,0xffecffecffecffec],[0xffffffff00500050,0xc080c080c080c080,0xfffffffff0a0f0a0,0xffffffffeaeac0c0,0xaaeeaaee00cc00cc,0x55555555aaaaaaaa,0xaaffaaffaaeeaaee,0xffffffff88888888,0xeeee0000eeee0000,0xe000e000e000e0,0xffffffff22222222,0xff44ff44ff44ff44,0xeeeecccc,0xffaaffaacc88cc88,0xf0f0f0f030303030,0xf000f000f0a0f0a0],[0xfafafafaaaaaaaaa,0x300030003000300,0xfffcfffcfffcfffc,0xffff0f00ffff0f00,0xc0d0c0d0c0c0c0c0,0xf0e0f0e0f0e0f0e0,0xaaef0000aaef0000,0x1010f0f01010f0f0,0xf020f020f020f020,0xffa0ffa000000000,0xffffffffffa0ffa0,0xaa20aa20aa20aa20,0x3f003f003f2a3f2a,0x6666666666666666,0xcc00cccccc00cccc,0xf000f000f0f0f0f0],[0xff00ff00500050,0x8a8a8a8a8a8a8a8a,0xf0a0f0affaaffaa,0xaaaaaaaa88888888,0xffffff00ff00ff00,0xbaba0000baba0000,0xf000f000500050,0x80808080aaaaaaaa,0x30303030f0f0f0f0,0xaaaaaaaaeeeeeeee,0x88888888aaaaaaaa,0xf0f0f0f000c000c0,0xffffaaaaaaaaaaaa,0xaaaaaaaaffffaaaa,0xa0a0a0a0a0a0a0a,0xffff0300ffff0300],[0xf0f0f000f0f0f00,0xff00f000ff00f0,0x15003f2a15003f2a,0xffffffff4444eeee,0xaaee004caaee004c,0x5500ffa05500ffa0,0x5f005f00000000,0xc0e0c0e0c0e0c0e0,0xff00ff004400cc,0xaaaa0000eeeecccc,0xffb0ff30ffb0ff30,0xff80ff80ff80ff80,0xf010f010f010f010,0xc0ffc0c0c0ffc0c0,0xd000d000d000d0,0xfafafafaeaeaeaea],[0xbfbfbfbf00000000,0xdcdcdcdcdcdcdcdc,0xffaf0000ffaf0000,0xffbaffbaffbaffba,0x55005500440044,0x50f0f00050f0f0,0xcceecceecceeccee,0xf0f0f0f04040c0c0,0xffff5555aaaa0000,0xbfbfbfbfaaaaaaaa,0xff2aff2aff2aff2a,0xaaaaaaaaeaeaeaea,0xf0fcf0fc00cc00cc,0xeaeaeaea00000000,0xbaba0000baba,0x8080808080808080],[0xffffffff00aa00aa,0xaaaaaaaafafafafa,0xfafafafafafafafa,0xf0f0fff0f0f0fff0,0xff00f000ff00f000,0x3333330033333300,0xffffaaaaffffaaaa,0xffffffff5000f0a0,0xfcecfcecfcecfcec,0xffffffff004000c0,0x6060606060606060,0xff10ff10ff10ff10,0xc0c0c0c0ffeaffea,0xeeaacc88eeaacc88,0x550055ffaaffaa,0xa0e000c0a0e000c0],[0x5555ffff4040c0c0,0xc000c0aaeaaaea,0xb0b0b0b0a0a0a0a0,0xaaffaaffaaeaaaea,0x5f5f5f5f00000000,0xcc40cc40cc40cc40,0xc0c0f0f0c0c0f0f0,0x44444444cccccccc,0xcccccccc44444444,0x88888888cccccccc,0xffccffcc,0xcc00cc,0xff00ff00ffccffcc,0xcc00cc00cccccccc,0x5050505040404040,0xffbbffbb00000000],[0xf0a0f0a0,0xff33ff00ff33ff00,0xffff0000ffaa0000,0xffaa0000ffff0000,0xffaaffaaffaa,0xcc40ccc0cc40ccc0,0xffffffffffc0ffc0,0xffffffff00c000c0,0xc000c000ea00ea,0xaaee0000aaee,0xf000f0f0f000f0f0,0xaa00aa00aaaaaaaa,0x55000000550000,0xff00ff00ffffff00,0xeeeeeeeeaaaaaaaa,0xf000f0],[0x3330333033303330,0xa0fca0fca0fca0fc,0xfffc0000fffc,0xff00fffcff00fffc,0xfffffcfcfffffcfc,0xf0f00000f0f0,0xfff00000fff0,0xff000000ff000000,0xbfa03f20bfa03f20,0x3f303f303f203f20,0x4400cc804400cc80,0xffffffff4040eaea,0xaaaa0000bbbb0000,0xec00ec00ec00ec,0xbaba1010baba1010,0x5544ffcc5544ffcc],[0xfabaf030fabaf030,0xf0f0f0f0f030f030,0x5544ffee5544ffee,0x3020302030203020,0xa0f00050a0f00050,0xfff0fff0ff30ff30,0xff00ff00ffa0ffa0,0xc040c040c040c040,0x44aaee0044aaee,0xaaaa0000eaeac0c0,0xbaba303000000000,0xfafaf0f0eaeac0c0,0xaaff00ffaaee00cc,0x3f3f3f3f3f003f00,0xfff0fff0ff40ff40,0xffff000044440000],[0xffffffff4040cccc,0xff44ffccff44ffcc,0x4444cccc,0xffbbffbbffaaffaa,0xccddccddcccccccc,0xcc88cc88cccccccc,0xe000c000e000c0,0x5050f0f04040c0c0,0x5500ff004400cc,0x880088aaaaaaaa,0xea00ea00c000c0,0x3f3f3f3f2a2a2a2a,0x5010501050105010,0xff00ffaaffaaffaa,0xffaaffaaff00ffaa,0xc0c0c0c0ffffc0c0],[0x5050505000000000,0x3030f0f03030f0f0,0xffccffccff00ff00,0xcccccccccc00cc00,0xf0f0f0f0f0f0,0xcfcfcfcf00000000,0xf0a0f000f0a0f000,0xff55ff00ff55ff00,0xaaaaaaaaaa00aa00,0x5500550055005500,0xfca0fca0fca0fca0,0xa3a0a3a0a3a0a3a0,0xffff5c5cffff5c5c,0xfffffc00fffffc00,0xffff00fcffff00fc,0xfcfcfc00fcfcfc00],[0xfcfc00fcfcfc00fc,0xa8a8a8a8a8a8a8a8,0xccccfcfcccccfcfc,0xf0000000f00,0xa0a0f0f0a0a0f0f0,0x88008800880088,0xfff0fff0ff00ffa0,0xf0f0f0f05000f0a0,0x336c336c336c336c,0x5f005fffa0ffa0,0x1050307010503070,0xbf103f30bf103f30,0xff00ff004000c0,0xffb0ffb0ffb0ffb0,0xffffffff5500ffa0,0xffa0ffa0cc80cc80],[0x5f005f004c004c,0xffb3ffb3ffa0ffa0,0xcc80cc80ffa0ffa0,0xccdfccdfcccccccc,0xcc80cc80cccccccc,0xaafa0050,0x5510ffba5510ffba,0xbbaa3322bbaa3322,0xfaeaf0c0faeaf0c0,0x4040c0c0,0xffbbff3300000000,0xaaeaaaea00c000c0,0xa0f0a0f0a0e0a0e0,0xf0f0f0f0e0e0e0e0,0xaaaa0000bfbf0000,0xaaea0000aaea0000],[0xc0c0eaeaeaeaeaea,0xeaeaeaeac0c0eaea,0xf070f070f070f070,0xbfbf0000bfbf0000,0xeaeaeaea40404040,0x40404040f0f0f0f0,0xdc00dc00dc00dc,0xff8cff8cff8cff8c,0xff50ff50ff00ff00,0xffffffffcc88cc88,0xc4c0c4c0c4c0c4c,0xffee0000ffee0000,0xffea0000ffea0000,0xffbb0000ffbb0000,0xf5f0f5f00000000,0xffaaffaa0000ffaa],[0xcccccccc4040c0c0,0xaaaa0000fafaf0f0,0xff8aff8aff8aff8a,0xffffffff55445544,0xff88ff88ffaaffaa,0xff3fff3fff00ff00,0xc000c000f000f0,0xd5d5c0c0d5d5c0c0,0xffc0ffc0ffeaffea,0x55dd55dd00cc00cc,0xaaeeaaee00000000,0xaaeeaaee,0xa020a020a020a020,0x5555555500440044,0xffff00cc00cc00cc,0x4055405540404040],[0xff00c000c000c0,0xfff0fff0ff00fff0,0xaaaaaaaa00880088,0x50d050d050d050d0,0xa0a0a0a080808080,0x44444444,0xffccff00ffccff00,0xffffffffcccc0000,0xffffffff33330000,0x8c8c0c0c8c8c0c0c,0xffffffff5050f0f0,0x5050f0f0,0xcc88cc00cc88cc00,0xffffffffffaaff00,0xffaaff00,0xcccccccc88888888],[0xc0c0c0c000000000,0x5544554455445544,0xc0c0c0ccccccccc,0xcccccccc0c0c0c0c,0xeeeeaaaaeeeeaaaa,0x2222aaaa2222aaaa,0x22222222aaaaaaaa,0xaaaaaaaa22222222,0xaaffaaaaaaffaaaa,0xaa00aaaaaa00aaaa,0xc0c0c0c0c0c0c0c,0xaa00aa00aa00aa00,0x5f5f5c5c5f5f5c5c,0x5c5c5c5c5c5c5c5c,0xfc000000fc,0xff00fc00ff00fc],[0xaaa0aaa0aaa0aaa0,0xfffffff0fffffff0,0xaaaaaa00aaaaaa00,0xf000f000f000f000,0xccc0ccc0ccc0ccc0,0xcccccc00cccccc00,0xffff00c0ffff00c0,0xffff00aaffff00aa,0xff550000ff550000,0xffff00f0ffff00f0,0xff0f0000ff0f0000,0x3f203f203f203f20,0xffffffff15003f2a,0xaaba0030aaba0030,0xeeaacc80eeaacc80,0xf000f003f203f20],[0x3f103f303f103f30,0xfaaaf0a0faaaf0a0,0x5500ff000000aa,0x10003000100030,0xeea0cc80eea0cc80,0xaaff005f00000000,0xefef4040efef4040,0x1010b0b01010b0b0,0xafff0050afff0050,0xffffffff5544ffcc,0xafafafaf008c008c,0xff73ff7350505050,0xff00ff000000aa,0xffeaffea,0x3f2a3f2a,0xffbaffba],[0xffffffffc080c080,0xff20ff20ff20ff20,0xffffffff30203020,0x55555555ffaaffaa,0xf0b0f0b0f0a0f0a0,0xc0d5c0d5c0c0c0c0,0xfff0fff0ff40ffc0,0xafef0000afef0000,0xccaaeeaaeeaaee,0xaaeeaaee00ccaaee,0xeaeaeaeaeaea,0x70007000700070,0x4040e0e04040e0e0,0x4400ee004400ee,0x40404040eaeaeaea,0xf000f000400040],[0xf000f000f0b0f0b0,0xffff444444444444,0xb3b3b3b3a0a0a0a0,0xffffffff10101010,0x3310331033103310,0xccdcccdcccdcccdc,0xffafffaf00000000,0xffafffafff00ff00,0xeaeaeeeeeaeaeeee,0x8c8c8c8ccccccccc,0xcccccccc40404040,0xaaaa0000fafa5050,0x40404040cccccccc,0x88880000cccccccc,0x7373737350505050,0x4040404050505050],[0xff50ff50ff40ff40,0x50505050ffff5050,0xffffffff33223322,0x33223322ffaaffaa,0xffaaffaa33223322,0xff3fff00ff3fff00,0x55005500400040,0xc080c080ffaaffaa,0xffffffaaffaaffaa,0xffeeccccffeecccc,0x500050f0f0f0f0,0xf0a0f0a000000000,0xfffafffaffaaffaa,0xf0a0f0a0f0f0f0f0,0x3010301030103010,0xf0f0f0f000a000a0],[0x33bb33bb00aa00aa,0xff55ff55cc44cc44,0x3310333033103330,0x3333333310103030,0x5040f0c05040f0c0,0xf0e0f0c0f0e0f0c0,0xc0d0c0f0c0d0c0f0,0xc4c0ccc0c4c0ccc,0x5555ffff5500ff00,0xffbbffbbaaaaaaaa,0xbb00bb00aa00aa,0x7070707050505050,0x50005000f000f0,0xffeaffeaffc0ffc0,0xa0e0a0e000c000c0,0xff3fff3fff2aff2a],[0xc0ffc0ffc0eac0ea,0xf000f000a000a0,0x2a2a2a2a,0xc000c0a0e0a0e0,0xd500d500c000c0,0xea00ea00eaeaeaea,0xf030f03000000000,0xf030f030,0xffaaffaaff88ff88,0xff55ff55ff44ff44,0xffff5555ffff4444,0xeaeaeaeaeac0eac0,0xeac0eac0eaeaeaea,0xc000c000ff00c0,0x6a6a6a6a6a6a6a6a,0x1515151500000000],[0xffffffff2a2a2a2a,0xffaaffaaff80ff80,0xf000f0000000f0,0xa0f0a0f0a0a0a0a0,0xc000c0f0f0f0f0,0xffa0ffa0ff80ff80,0xfa00fa00ea00ea,0xa0a0a0a2a2a2a2a,0xaa00aa00880088,0xaa00aa00aa22aa22,0xfafafafafaaafaaa,0xa000a000a000a0,0xffafff00ffafff00,0x50dc50dc50dc50dc,0xcccccccccccc,0xcfcf0000cfcf0000],[0xcc88ffaacc88ffaa,0xffffffffffaa0000,0xaa00aa,0xff55ff5500000000,0x30ba30ba30ba30ba,0xdcdcfcfcdcdcfcfc,0x3322330033223300,0x8888cccc8888cccc,0xffffffff55550000,0xff33ff33aa22aa22,0xc0c0c0c040404040,0xbbbbaaaabbbbaaaa,0x8888aaaa8888aaaa,0xffffffff00ff0000,0xba00ba00ba00ba,0x30ff303030ff3030],[0xff330000ff330000,0xa0a0a0aaaaaaaaa,0xaaaaaaaa0a0a0a0a,0xcc00ccffff00cc,0x3232323232323232,0x5454545454545454,0xf0c0f0c0f0c0f0c,0xf3f0f3f0f3f0f3f0,0xcfcccfcccfcccfcc,0xffff005cffff005c,0x5f5f5c005f5f5c00,0x5c005c005c005c,0xcc00fc00cc00fc00,0xcc00fc00cc00fc,0xfcccfcccfcccfccc,0xccfcccfcccfcccfc],[0xa0aaa0aaa0aaa0aa,0xaaaaa0a0aaaaa0a0,0xff00fff0ff00fff0,0xccc0ccc0ccc0ccc,0xafaaafaaafaaafaa,0x20a020a020a020a,0xaaaa02aaaaaa02aa,0xaaaa22aaaaaa22aa,0xaaa02aa0aaa02aa,0xfc000000fc00,0x33cc33cc33cc33cc,0xcc000000cc00,0xf000fc00f000fc00,0xfff03330fff03330,0xaaaaaaa0aaaaaaa0,0x30f030f030f030f0],[0xffcc0000ffcc,0xf0fcf0fcf0fcf0fc,0xccff0000ccff0000,0xf0f0fcfcf0f0fcfc,0xff00ffccff00ffcc,0xccccffccccccffcc,0x330000003300,0xffffccccffffcccc,0xc000c000c000c,0xfa00fa00fa00fa,0x3333222233332222,0xff00aa00ff00aa00,0xfefefefefefefefe,0xfcfc0000fcfc0000,0xffaaaaaaffaaaaaa,0xaaff00ffaaea00c0],[0x4e004e004e004e,0xff40ffe0ff40ffe0,0x4e004c004e004c,0x44004c0044004c,0x88cc004c88cc004c,0xaaff005faaaa0000,0xbaba1010,0xffffffff5544ffee,0xffeeff44ffeeff44,0xbaaa3020baaa3020,0xffaac080c080c080,0x3060306030603060,0xc090c090c090c090,0x3c6c3c6c3c6c3c6c,0xf5f0f5ff0a0f0a0,0x5555ffff4040eaea],[0xeaea4040,0xffff5555eaea4040,0x55555555eaeaeaea,0xffff4040eaea4040,0x15151515eaeaeaea,0xc0aaeaaaeaaaea,0xaaeaaaea00c0aaea,0x5a5a5a5a6a6a6a6a,0xaa55aa55aa66aa66,0xfff8fff8ff88ff88,0xfff0fff0ff80ff80,0x9090909090909090,0x66006600660066,0x6262626262626262,0xf8f8f8f8f888f888,0x4040eeee4040eeee],[0x44eeee0044eeee,0xbbbb111100000000,0xaaeeaaee00440044,0x440044aaeeaaee,0xf0f4f0f400440044,0xafafafaf04040404,0xffaaffaa44004400,0xaaaa0000eeee4444,0xaaaa4444eeee,0xe0e04040e0e04040,0xee004400ee0044,0xf400f400440044,0x40f040f040404040,0xf0f0404040404040,0xff004400440044,0x44004400ff0044],[0xa0ffa0ffa0eca0ec,0x9c9c9c9c9c9c9c9c,0xbfbf1010bfbf1010,0xff50ff50cc40cc40,0xffafffafcc8ccc8c,0x3373337300500050,0xafaf0000ffff5050,0x4545444445454444,0xafafafaf50505050,0xfafa5050aaaa0000,0xaaaaaaaa50505050,0xaaaa5050fafa,0xffafffafff8cff8c,0x73007300500050,0xff005000500050,0x50005000ff0050],[0x5500ffaa,0xaaaa0000ffaaffaa,0xaaff0055aaaa0000,0xffff5555ffaa5500,0xffea0000ffea,0xffbfffbfffaaffaa,0xffeaffeac0c0c0c0,0x3f3f3f3f3f2a3f2a,0xffba0000ffba0000,0xffbaffba00000000,0x3075307530303030,0x3366336633663366,0xfcf8fcf8cc88cc88,0x44ffee0044ffee,0xffee0044ffee0044,0xf0a0f0a0c080c080],[0xf5f0f5f0c4c0c4c,0xf0a0f0a3f2a3f2a,0x50005030703070,0xf0a0f0a0f0b0f0b0,0xc080c080f0a0f0a0,0x3070307000500050,0xf3b3f3b3f0a0f0a0,0xffa0ffa0ff00ff00,0xcfdfcfdfcccccccc,0xc080c080cccccccc,0xffffffff0044cccc,0xffbb333300000000,0x55ffff0000ffaa,0x3070307030303030,0xf0f0f0a0f0a0f0a0,0xf0f0005000500050],[0xf050f050c040c040,0xc0c0c0c0c0eac0ea,0xff55ff55c040c040,0xf0faf0fac0eac0ea,0xffffffffe0e0c0c0,0xe0e0c0c0,0xd5d5ffffc0c0c0c0,0xeaeac0c0aaaa0000,0xc0c0eaea0000aaaa,0xd500c000d500c0,0x50105010f030f030,0x55555555c0c0c0c0,0xff00ff00ea00ea,0xf0fcf0fca0eca0ec,0xffc0ffc0ff40ff40,0xf030f03050105010],[0xfff0fff0ffaaffaa,0xff00ff00ff2aff2a,0xffd5ffd5ffc0ffc0,0x55d555d500c000c0,0x50d050d000c000c0,0xffff0000eaea0000,0xff00ff00ffeaffea,0xeaea0000ffff0000,0xeaffeaffeaeaeaea,0xffffeaeaeaeaeaea,0xff2aff2a,0xffff000040400000,0xffff404040404040,0x5555555555405540,0xffffffc0ffc0ffc0,0xaaea0000aaea],[0xaaeaaaea00000000,0xaaeaaaea,0x5555555500400040,0xffff00c000c000c0,0x8080aaaa0000aaaa,0xff55ff55ff40ff40,0xffff5555ffff4040,0xaaaa0000eaea0000,0xaaaa0000eaea,0xff80ff80ffaaffaa,0x4055404040554040,0xd5d5d5d5d5c0d5c0,0xbfbfbfbfbfaabfaa,0x5555404040404040,0xffff5510ffff5510,0x4400cccc4400cccc],[0xffeeff00ffeeff00,0xa0e0a0eaaeeaaee,0xace0aceaaeeaaee,0xaaeeaaee0ace0ace,0xf0f000c000c000c0,0xd0005000d00050,0xf020f0a0f020f0a0,0xffe0ffe0ffa0ffa0,0xd000d000500050,0xf020f020f0a0f0a0,0x50005000700070,0xf0a0f0a0f080f080,0xffa0ffa0ffb0ffb0,0xf050f050f040f040,0xfafa0000eaea0000,0xafaf0000bfbf0000],[0xaaff0000aaee0000,0xffaa0000ffbb0000,0xffa0ffa0ffe0ffe0,0xf050f050f010f010,0x50005000d000d0,0xf0a0f0a0f020f020,0x70007000500050,0xf080f080f0a0f0a0,0xf0005000500050,0x50005000f00050,0xe0a0e0e0e0a0e0e0,0xf000f0a0f0a0f0a0,0xf0a0f0a0f000f0a0,0xff70ff70ff70ff70,0xf0f0f0f080808080,0xff00ff00880088],[0xf0f0f0f070707070,0xb8b8b8b8b8b8b8b8,0xf8f8f8f888888888,0x88ff88ff88888888,0xe0e00000e0e00000,0x1f1f00001f1f0000,0xee000000ee0000,0xff110000ff110000,0xee00eeeeee00eeee,0xffd0ffd0ffd0ffd0,0xb000b000b000b0,0xf0f0f0f0b0b0b0b0,0x7474747474747474,0xf4f4f4f444444444,0x44ff444444ff4444,0x44ff44ff44444444],[0x44444444ffff4444,0xff00ff00a000a0,0x5f5f5f5f4c4c4c4c,0xa0ffa0ffa0a0a0a0,0xefef0000efef0000,0xffff0050ffff0050,0xafaf0000ffff0000,0xffff0000afaf0000,0xff00ff00ff50ff50,0x7373505073735050,0x4040505040405050,0xafafafaf8c8c8c8c,0x50ff505050ff5050,0x5000505050005050,0x50ff50ff50505050,0x5000500050505050],[0xffff505050505050,0x505050505050,0x5050505000005050,0x3322ffaa3322ffaa,0xffbbffaaffbbffaa,0xf0a00000f0a00000,0xf5f00000f5f0000,0xffaaffaa0f0a0f0a,0x44cccc0044cccc,0x55ffff00000000,0xf0a0f0f0f0a0f0f0,0xffffffff00550000,0xffaaffaaffffffaa,0x30b030b030b030b0,0xf0f0f0f0f050f050,0x2a002a002a002a],[0x8a008a008a008a,0xf0faf0fa00aa00aa,0xa0a00000f0f0f0f0,0xff55ffffff00ff00,0x7070303070703030,0xffa0fff0ffa0fff0,0xf050f000f050f000,0x7575303075753030,0x55dd00cc55dd00cc,0xff00ffffaa00aaaa,0xf000f000f050f050,0xfff0fff0ff50ff50,0xcc00cc00cc88cc88,0xcc00cc00440044,0xf0f0f0f0aaaaaaaa,0xff00ffaaaaaaaa],[0xa000a000f000f0,0xffffffff80808080,0x1515000015150000,0xaa2aaa2aaa2aaa2a,0xeaeaaaaaeaeaaaaa,0x2a2aaaaa2a2aaaaa,0xffffffffc0c00000,0xbfbfaaaabfbfaaaa,0x8080aaaa8080aaaa,0xffffffff3f3f0000,0xeaeaeaeaaaaaaaaa,0x2a2a2a2aaaaaaaaa,0x3f3f0000ffff0000,0xffff0000c0c00000,0xaaaaaaaa2a2a2a2a,0x5070507050705070],[0xa0b0a0b0a0b0a0b0,0xfaeafaeafaeafaea,0xfabafabafabafaba,0xaaaaaaaaaaeeaaee,0xcc00ccf0fcf0fc,0xd0d05050d0d05050,0xff22ffaaff22ffaa,0xbabafafababafafa,0xff30fff0ff30fff0,0x7070505070705050,0xff88ffaaff88ffaa,0xeaeafafaeaeafafa,0xffc0fff0ffc0fff0,0xc000f000c000f0,0x5511550055115500,0xf030f000f030f000],[0xe0e0e0e0a0a0a0a0,0xee00ee00aa00aa,0xd0d0d0d050505050,0xff22ff22ffaaffaa,0x5050505070707070,0xa0a0a0a0b0b0b0b0,0xf0f00000c0c00000,0xf0f00003f3f0000,0xff00ffffcc00cccc,0xff000000cc0000,0xff000000ff330000,0xa0a0a0a0e0e0e0e0,0xaa00aa00ee00ee,0x50505050d0d0d0d0,0xffaaffaaff22ff22,0xfafafafababababa],[0xbbbb0000aaaa0000,0xbbbb0000aaaa,0xaaaaaaaaaafaaafa,0xf000f000f0,0xfa00fa00aa00aa,0xfafa0000aaaa0000,0xfafa0000aaaa,0xff0aff0affaaffaa,0xaa00aa00fa00fa,0xffaaffaaff0aff0a,0x5500550055505550,0x50f0505050f05050,0xeeaaeeeeeeaaeeee,0x30f0303030f03030,0xfaaafafafaaafafa,0x5050505050f050f0],[0xa0a0a0a0a0f0a0f0,0xaaff0000aaaa0000,0xaaff0000aaaa,0x50f050f050505050,0xf0f0505050505050,0x50505050f0f05050,0xfafafafaaaaafafa,0x5500550055555500,0xf000f000f0f0f000,0x88888888,0x7777777700000000,0xa0a0a0a0,0x5050000050500000,0xc0c00000c0c00000,0xaa88aa88aa88aa88,0xcccccccc0000cccc]]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x7f607f607f607f6
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf000f000f000f,3,[0,1],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,4,[3,0,1],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_4:SliceProp true s3_R s3_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_5:SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[3,0,2],true):=mkSlice (w:=2) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_6:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[3,1,2],true):=mkSlice (w:=1) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf000f000f000f,3,[0,1],false),(0x1111111111111111,3,[2,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,3,[3,0,2],true),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
 · exact s3_s_4
 · exact s3_s_5
 · exact s3_s_6
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,4,5,6,7,8,9,10],[0,3,11,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,16,32,64,0x80,0x100,0x200,0x400]
def s3_QM:List Nat:=[1,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 7 7 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (65538,4) else (1,4))) else (65537,2)) else (0,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_4:=s3s 2 [0x3854b2d2855492e]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 10 [0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:2=s3_d_4.length:=rfl
def s3_d_5:=s3s 8 [0xd83e82a3ae075c0f841f23d1e2851e2851f]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=2) (nx:=s3_x_4) (s3h 14 10 [0x116324ff6320e16]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
set_option maxHeartbeats 0 in
theorem s3_n_5:8=s3_d_5.length:=rfl
def s3_d_6:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nl:=8) (nx:=s3_x_5) (s3h 14 10 [0x12f13e]) s3_cfg s3_l_5 s3_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T:Nat:=0x6e6e6e6e6e6e6e6e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32,64]
def s4_QM:List Nat:=[1,16,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 0x1249 0x7fff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x1bfc1bfc1bfc1bfc
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s5_B s2_B s2_L (by decide+kernel)
theorem s5_s_3:SliceProp true s5_R s5_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_4:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_5:SliceProp true s5_R s5_T (0x3333333333333333,4,[2,3,0],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x5555555555555555,4,[2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,4,[2,3,0],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
 · exact s5_s_3
 · exact s5_s_4
 · exact s5_s_5
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x800,0x1000]
def s5_QM:List Nat:=[1,2,0x400,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 6 6 63 10 6 64 0x41041041041041 0xfffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65538,5) else (14,5)) else (65544,4)) else (bif bt v 3 then (65540,4) else (65539,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s5s:=Packed.states g_in4 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_4:=s5s 10 [0x15447cb847d53c7d5347c80c7c26c7dc06f95b80b72d3530df2e4170b72e]
set_option maxHeartbeats 0 in
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s5h 2 9 [44]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide+kernel)
def s5_x_4:=toC256 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4:10=s5_d_4.length:=rfl
def s5_d_5:=s5s 7 [0x37c7c3447c2dc7f60fb81f3531e4171e]
set_option maxHeartbeats 0 in
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nl:=10) (nx:=s5_x_4) (s5h 55 9 [0xd62d3cd9120896bd9e68246441067087c35918c]) s5_cfg s5_l_4 s5_n_4 rfl (by decide+kernel)
def s5_x_5:=toC256 s5_d_5
set_option maxHeartbeats 0 in
theorem s5_n_5:7=s5_d_5.length:=rfl
def s5_d_6:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_6:LevelN true s5_T 6 s5_d_6:=levelStep_fast (nl:=7) (nx:=s5_x_5) (s5h 11 9 [0x38e0e610]) s5_cfg s5_l_5 s5_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T:Nat:=0xbcbcbcbcbcbcbcbc
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,16,32,0x80]
def s6_QM:List Nat:=[1,2,64]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 0x1249 0x7fff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0x1e1e1e1e1e1e1e1e
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,8,16]
def s7_QM:List Nat:=[1,32,64,0x80]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 0x1111 0xffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x8bfc8bfc8bfc8bfc
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s8_QM:List Nat:=[1,2,0x400,0x1000,0x2000,0x4000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s8h 3 6 [36]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x2e2e2e2e2e2e2e2e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[2,4,8,32]
def s9_QM:List Nat:=[1,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T:Nat:=0xacfcacfcacfcacfc
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s10_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0xacccacccacccaccc
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s11_B s2_B s2_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def s11_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x35fa3fc035fa3fc
def s12_R:List Nat:=[0,1,2,3,4]
def s12_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xa0a00000a0a,3,[1,3],false):=mkSlice (w:=1) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x22002200220022,3,[2,4],false):=mkSlice (w:=1) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0x3030303030303030,3,[4,3,0],true):=mkSlice (w:=4) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0x33003300330033,4,[2,4,0],false):=mkSlice (w:=0) s12_B s4_B s4_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0x505050505050505,4,[4,1,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_5:SliceProp true s12_R s12_T (0x50500000505,3,[1,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_6:SliceProp true s12_R s12_T (0x1111111111111111,4,[4,2,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_7:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,7,[1,3,2,4],false):=mkSlice (w:=1) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_8:SliceProp true s12_R s12_T (0x111100001111,3,[2,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_9:SliceProp true s12_R s12_T (0x3333333333333333,7,[0,3,4,2],false):=mkSlice (w:=0) s12_B s5_B s5_L (by decide+kernel)
theorem s12_s_10:SliceProp true s12_R s12_T (0xffff0000ffff,6,[0,2,1,3],false):=mkSlice (w:=0) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_11:SliceProp true s12_R s12_T (0x8888888888888888,3,[4,3,2],true):=mkSlice (w:=3) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_12:SliceProp true s12_R s12_T (0xff000000ff00,3,[1,2,0],true):=mkSlice (w:=8) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_13:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[4,1,2,0],true):=mkSlice (w:=8) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_14:SliceProp true s12_R s12_T (0x555500005555,4,[1,2,3],false):=mkSlice (w:=0) s12_B s7_B s7_L (by decide+kernel)
theorem s12_s_15:SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c0,3,[4,3,0],true):=mkSlice (w:=6) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_16:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[4,3,0,2],true):=mkSlice (w:=2) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_17:SliceProp true s12_R s12_T (0x333300003333,4,[0,2,3],false):=mkSlice (w:=0) s12_B s6_B s6_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xa0a00000a0a,3,[1,3],false),(0x22002200220022,3,[2,4],false),(0x3030303030303030,3,[4,3,0],true),(0x33003300330033,4,[2,4,0],false),(0x505050505050505,4,[4,1,3],false),(0x50500000505,3,[1,3],false),(0x1111111111111111,4,[4,2,3],false),(0xaaaaaaaaaaaaaaaa,7,[1,3,2,4],false),(0x111100001111,3,[2,3],false),(0x3333333333333333,7,[0,3,4,2],false),(0xffff0000ffff,6,[0,2,1,3],false),(0x8888888888888888,3,[4,3,2],true),(0xff000000ff00,3,[1,2,0],true),(0xff00ff00ff00ff00,4,[4,1,2,0],true),(0x555500005555,4,[1,2,3],false),(0xc0c0c0c0c0c0c0c0,3,[4,3,0],true),(0xcccccccccccccccc,4,[4,3,0,2],true),(0x333300003333,4,[0,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
 · exact s12_s_5
 · exact s12_s_6
 · exact s12_s_7
 · exact s12_s_8
 · exact s12_s_9
 · exact s12_s_10
 · exact s12_s_11
 · exact s12_s_12
 · exact s12_s_13
 · exact s12_s_14
 · exact s12_s_15
 · exact s12_s_16
 · exact s12_s_17
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,1,2)]),(8,[]),(7,[(1,1,3)]),(9,[(0,0,3)]),(10,[]),(7,[]),(9,[(3,1,3)]),(9,[(1,1,2)]),(9,[(1,1,3)]),(7,[(1,0,2)]),(11,[]),(9,[]),(9,[(3,2,3)]),(9,[(1,2,3)]),(12,[]),(13,[]),(7,[(1,0,2),(2,4,1)]),(14,[]),(15,[]),(16,[]),(17,[]),(9,[(3,0,3)]),(9,[(3,2,3),(3,0,3)]),(7,[(2,0,2)])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,8,9,13,15,16,17,18,19,20,22,24,25],[0,1,10,11,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def s12_QM:List Nat:=[1,2,0x400,0x800,0x1000,0x4000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 31 31 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (65538,7)) else (bif bt v 6 then (65536,7) else (52,7))) else (bif bt v 5 then (bif bt v 6 then (47,7) else (41,7)) else (bif bt v 6 then (37,7) else (36,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (34,7) else (26,7)) else (bif bt v 6 then (11,7) else (10,7))) else (bif bt v 5 then (35,6) else (9,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (8,6) else (7,6)) else (65539,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (2,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s12s:=Packed.states g_in5 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_2:=s12s 1 [0x1362ce27e60]
set_option maxHeartbeats 0 in
theorem s12_l_2:LevelN true s12_T 2 s12_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 34 [0]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide+kernel)
def s12_x_2:=toC256 s12_d_2
set_option maxHeartbeats 0 in
theorem s12_n_2:1=s12_d_2.length:=rfl
def s12_d_3:=s12s 19 [0x2aa960d65c20c9a05a5c1719a400b4b8167123400b4b83428280169702ce6855328e0d200d64a383011f9470690051c1ab9c0814d54d1c0a382e3380b4947060,0x1c0b389f9a1c0b38a09c1c04d8b39c022c26cd09fa00b9c26cd1c026cd1729c1c]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=1) (nx:=s12_x_2) (s12h 4 34 [0xbc4fc]) s12_cfg s12_l_2 s12_n_2 rfl (by decide+kernel)
def s12_x_3:=toC256 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3:19=s12_d_3.length:=rfl
abbrev s12L4:=LevelN true s12_T 4
theorem s12g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 3 31 31 19 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s12_PM s12_QM s12_C16 s12_K16 s12_t.perms s12_x_3 Wp hs=true):s12L4 Wp:=levelStep_fast (nl:=19) (nx:=s12_x_3) hs s12_cfg s12_l_3 s12_n_3 rfl h
def s12d4_0:=s12s 40 [0x424690705c668f02d2e0d1a05a459c9c51c1a5574814706aa692051c20d9c1c1aa9a3c14706880d2051c1a141481029470692051c04d9a481470246701692846,0x68b94f0116e026cd24026cd09f9e0ba426cd1e081426cd1c0d6dc1a3c1acb834682077068d0e0b8cd091a405a5c1a123400b48b3891999c1a12314148102b83,0xc0b39e022dc1a13f44173b83478706907cf0e1064b06880c4fcf047ee0d1a08fdc1a3c383572c383573478706850428520116e0d0a0a41c1a41d3c1aeb834787,0x22d]
set_option maxHeartbeats 0 in
theorem s12l4_0:s12L4 s12d4_0:=s12g4 (s12h 92 34 [0x7b83d49b56e889e13d60de8771ac81f830bab17f03671d598ee1834270c2f3bacc69c7acc4f07ac39f7f3bacc60]) (by decide+kernel)
def s12d4_1:=s12s 6 [0x11613627e652e709b2a84d972955c1b09a3c3835f3478702ce58]
set_option maxHeartbeats 0 in
theorem s12l4_1:s12L4 s12d4_1:=s12g4 (s12h 11 41 [0x18df00c2fef03e019df00cafe0]) (by decide+kernel)
def s12_d_4:=(s12d4_0++s12d4_1)
theorem s12_l_4:s12L4 s12_d_4:=(LA s12l4_0 s12l4_1)
def s12_x_4:=toC256 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4:46=s12_d_4.length:=by decide+kernel
abbrev s12L5:=LevelN true s12_T 5
theorem s12g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 4 31 31 46 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s12_PM s12_QM s12_C16 s12_K16 s12_t.perms s12_x_4 Wp hs=true):s12L5 Wp:=levelStep_fast (nl:=46) (nx:=s12_x_4) hs s12_cfg s12_l_4 s12_n_4 rfl h
def s12d5_0:=s12s 40 [0xe1c1a1413c102b834787013668f0e0d20d9e1c1a1413e3809b347c706837cf01a2e0d1e1c1a123380b49a12333383424678169344e28e0d1c0a3834782824656,0xc04d9d426c4fcba5d21365d20509b2a9adb82e903b826b83631413e3809b3633e0b38f822c59cbc40e689ce0d0509e022dc1a3c383427e782e97068f0e0d1019,0x3841f2e90189f9748fdc1348fdc175c0a08509d422dc0a09d5c20e974d75c175c17297422d]
set_option maxHeartbeats 0 in
theorem s12l5_0:s12L5 s12d5_0:=s12g5 (s12h 221 34 [0x5841bb816047088c4618b74b94691bb851b87a2df3c334ab0dc79bab17981210909664258903f074dbc9f06eeb0c27583a8c9660c771374fd3e5ac664eb3060,0xa76f7351ba40a2249107264b4a10d454e2a722a70152851b2c411f6e82d2ba027a7d66eac464b11dab16e690261847bda272956e]) (by decide+kernel)
def s12d5_1:=s12s 9 [0x459209759acd9556cba6caab25d706c25d706be5d704825908b704827908b7027e6d2e7705d]
set_option maxHeartbeats 0 in
theorem s12l5_1:s12L5 s12d5_1:=s12g5 (s12h 19 71 [0x265f436025df121c476027df58013afe]) (by decide+kernel)
def s12_d_5:=(s12d5_0++s12d5_1)
theorem s12_l_5:s12L5 s12_d_5:=(LA s12l5_0 s12l5_1)
def s12_x_5:=toC256 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5:49=s12_d_5.length:=by decide+kernel
def s12_d_6:=s12s 40 [0x2e9705d704065d702825d205705d701365d701be5d0d1705d706c65c341425e08b345e341be5e0d1345e7068b0e0d170d091958d091978a1a2b14345e16b345c,0xa1c7e4823f08b2412fa128f822d094bc1165d64f5651f9b28f558c7c40e2f2071fab08f957c7a5da3f4231fa108f8345084bcaba3d701425d08b705d7027e5d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nl:=49) (nx:=s12_x_5) (s12h 351 34 [0xba4083f111394558d93f10d825fd8b9a1c26c5640f4df880f95cc33432045c102f41999aebe8f9d76e6e32638c1c9dc0f83b8659dcc6fcc57ee18ae604142b07,0x88bd5c5b3bba6259d9fc296de8b09d97293ee05c422b2b55111d822c701628884d0cca8dac358ab3a4c972a6928a37c28dc3d0745546cdeab099a55c3704245b,0xfe23b42ea1562ec4e486b69da1373d881c6d6255d07786a4eff8ad0b821999c874810509924fc6d621b11b166454323fc476bb1038d9d8a2a970ad47668a325]) s12_cfg s12_l_5 s12_n_5 rfl (by decide+kernel)
def s12_x_6:=toC256 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6:40=s12_d_6.length:=rfl
def s12_d_7:=s12s 10 [0x508fc22c7e5d63f0c11f86f8fc80fc3447e84e3f703d343e]
set_option maxHeartbeats 0 in
theorem s12_l_7:LevelN true s12_T 7 s12_d_7:=levelStep_fast (nl:=40) (nx:=s12_x_6) (s12h 121 34 [0xe0a805690816a43704c90c21632b23b2da9515191cb16f2c5322a617c2e20a20b99610c11158d0a50735432ebcdf884670666668c1c9aba6499868cc26515387,0xb0913a476432c5465ea85a]) s12_cfg s12_l_6 s12_n_6 rfl (by decide+kernel)
def s12_x_7:=toC256 s12_d_7
set_option maxHeartbeats 0 in
theorem s12_n_7:10=s12_d_7.length:=rfl
def s12_d_8:=s12s 1 [31]
set_option maxHeartbeats 0 in
theorem s12_l_8:LevelN true s12_T 8 s12_d_8:=levelStep_fast (nl:=10) (nx:=s12_x_7) (s12h 9 34 [0xccc9c67bb891]) s12_cfg s12_l_7 s12_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T:Nat:=0x2c2c2c2c2c2c2c2c
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s13_B s0_B s0_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[4,8,32]
def s13_QM:List Nat:=[1,2,16,64,0x80]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 0x421 0x7fff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in3 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [7]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x2ac82ac82ac82ac8
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s14_B s9_B s9_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s14_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 2 [0x8c14820d32a]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 6 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC256 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:=s14s 3 [0xc0f84e8f821b]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=2) (nx:=s14_x_3) (s14h 4 6 [98]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:3=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=3) (nx:=s14_x_4) (s14h 4 6 [0x863]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x2828282828282828
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[8,32]
def s15_QM:List Nat:=[1,2,4,16,64,0x80]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 63 2 6 64 65 0xfff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in3 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [7]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0xace0ace0ace0ace0
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s16_B s6_B s6_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x8000]
def s16_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x4000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 2 [0x5691e5671d]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 7 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC256 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:2=s16_d_3.length:=rfl
def s16_d_4:=s16s 3 [0x6f8fa138f881e]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=2) (nx:=s16_x_3) (s16h 1 7 [0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC256 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=3) (nx:=s16_x_4) (s16h 3 7 [0xbe]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:Nat:=0xaca0aca0aca0aca
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s9_B s9_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s17_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0x2ce02ce02ce02ce
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s18_B s2_B s2_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,4,8,64,0x80,0x200]
def s18_QM:List Nat:=[1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x2aacea002aacea0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x333300003333,4,[0,2,3],false):=mkSlice (w:=0) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s19_B s13_B s13_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0x2222222222222222,4,[4,2,3],false):=mkSlice (w:=1) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0x222200002222,3,[2,3],false):=mkSlice (w:=1) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xf000f000f000f00,3,[0,1,4],false):=mkSlice (w:=8) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xf0f00000f0f0,3,[1,0,3],false):=mkSlice (w:=4) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false):=mkSlice (w:=6) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0xffff0000ffff,6,[1,0,3,2],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false):=mkSlice (w:=0) s19_B s14_B s14_L (by decide+kernel)
theorem s19_s_13:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_14:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false):=mkSlice (w:=1) s19_B s5_B s5_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x333300003333,4,[0,2,3],false),(0x808080808080808,3,[3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x2222222222222222,4,[4,2,3],false),(0x222200002222,3,[2,3],false),(0xf000f000f000f00,3,[0,1,4],false),(0xf0f00000f0f0,3,[1,0,3],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0x8888888888888888,4,[2,3,4],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0xffff0000ffff,6,[1,0,3,2],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
 · exact s19_s_9
 · exact s19_s_10
 · exact s19_s_11
 · exact s19_s_12
 · exact s19_s_13
 · exact s19_s_14
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(3,0,2)]),(12,[(0,1,2)]),(11,[]),(12,[]),(13,[]),(14,[(0,0,3)]),(14,[(3,2,3)]),(12,[(2,1,3)]),(14,[(1,2,3)]),(14,[(1,1,3)]),(14,[(1,1,2)]),(14,[(3,1,3)]),(14,[]),(14,[(3,0,3)]),(11,[(0,2,3)]),(12,[(0,1,3)]),(14,[(3,0,3),(3,2,3)]),(14,[(0,0,3),(3,1,3)]),(11,[(3,2,3)]),(14,[(1,1,3),(2,4,2)]),(12,[(0,1,2),(3,4,0)]),(14,[(1,1,2),(0,4,3)]),(12,[(2,1,3),(0,1,2)]),(14,[(3,2,3),(1,4,1)]),(14,[(1,1,2),(3,4,3)]),(14,[(3,2,3),(1,1,2)]),(14,[(1,1,2),(3,1,3)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[5,7,9,10,11,14,15,17,19,21,23,25],[0,1,2,3,4,6,8,12,13,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[32,0x80,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000]
def s19_QM:List Nat:=[1,2,4,8,16,64,0x100,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 38 38 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (43,7) else (41,7)) else (bif bt v 6 then (34,7) else (21,7))) else (bif bt v 5 then (bif bt v 6 then (17,7) else (13,7)) else (65540,6))) else (bif bt v 4 then (bif bt v 5 then (65539,6) else (65538,6)) else (bif bt v 5 then (18,6) else (15,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (9,6)) else (11,5)) else (bif bt v 4 then (10,5) else (8,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65541,4)) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (1,3)) else (0,2)))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 4 [0xc112b0a13104589587e9903044ac3f4d018235e13661]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 41 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
def s19_x_3:=toC256 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3:4=s19_d_3.length:=rfl
def s19_d_4:=s19s 22 [0x12b2b095ab59685f44acb82862565a0c109b0a13186089596834426c4ace41a22565a08b09b0fd3289587e971c12187e9a430426c3f4d235e136550c11af7069,0x5711f093ab785b9b08fc50c274d228613a25678127143248938ed9315b47c2561425608b]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=4) (nx:=s19_x_3) (s19h 23 41 [0x5f04b805fe0b22b7efcff920b397e3f9]) s19_cfg s19_l_3 s19_n_3 rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:22=s19_d_4.length:=rfl
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 38 38 22 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=22) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 40 [0xc22c26caeae63f35b1f8a184d96c4ac7c1362565e704865b0c1701426b0c109b2d86884d94c34426cb6116e03f4da1361fa5d0c1701fa691af705d0d17013a79,0x27437cf21a228613a7909d1db0df3e06884e8ed9f049c2749aaea3d1430b72c8ed86f97834476cbc16e3b65c3611f9af8fc22c4fc9e2821425735d1f84d85095,0xa1c274ba51213a5d0c109d0a13686084e86f9e4274d9cba13a5da5d14309d2033c8a184d84e9e450c]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 107 41 [0x318c61663048c752231cbe25d80bb82bb8a414c252106515993294949dc4535159614bfa1ac97c650149e7f920d83c887905993fdb92599923fdcd1c]) (by decide+kernel)
def s19d5_1:=s19s 25 [0xc6bc9e18235e4f5791f94485b9743042dc284da16e5da5d1270b7577368938d785b9b449c2dc284da11624e16e6d08b0b70fd368938d793c49c2849e11624e4f,0x11624e5166d0c12430a13386094485099c304a1c284d61821be1426b57d1f17085097422ca2c3f4da4861fa4f2070fd27abd8fc22]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 24 61 [0xb05c9af0963c7e48b049caefb05c]) (by decide+kernel)
def s19_d_5:=(s19d5_0++s19d5_1)
theorem s19_l_5:s19L5 s19_d_5:=(LA s19l5_0 s19l5_1)
def s19_x_5:=toC256 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:65=s19_d_5.length:=by decide+kernel
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 38 38 65 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nl:=65) (nx:=s19_x_5) hs s19_cfg s19_l_5 s19_n_5 rfl h
def s19d6_0:=s19s 40 [0x309d2e84e8ed97027437cbe1a213a5f09d0b72a84e85b977604e97450c762863f1db1f380a12f845b82f89f8fc5047e1363f0c1705b0d1705b701fa5d7013a5d,0x89385b9742dc284be11616e5f0b70fd2e8938bc49c7e16e60bab063f5811fec0a12f84e85097422c274ba18213a5d09d0df2e86884e9742755fcb228613a5914,0x5b86f9743442dcbab0a16e4d1270b726]
set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 330 41 [0x5c40cfaaa41c512e4e2dc1c351226aabab2ca4c44828ad1499ea4829b5a292090a410b37455657514c2ee0fbb933cee49fc17041d6e6fc9d06c93c116870915c,0x22ca91b7047d82e4641aaf4051c51b48222b2add208c47166923e070466aaabc45b83884a2594ca0e2906a107426df15449cd4d7041bf274555c25dc5509dc90,0x1172621920824382c108ec24964ec9610b45d9e129e2017b3524f0576b044b277ca25a20ec57354f0678b05cec1095663b16]) (by decide+kernel)
def s19d6_1:=s19s 39 [0xcbb47e8463f0d10a12f86886f96cb847a1a25c25d4291e868a1497422c3f49e1821fa4f0df0fd2f86887e97c6bc7eb123f5871f85b85097422c2dcba18216e5d,0xf0a158d2fac585097c22c2849e4823f28b1e84594597422ca2cbe8563d08b42b2e9218fc30490cbe5123f0c12892f86085093c37c284be1821be5b3671f9038f,0x509b397ca1c7e50e1425]
set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 332 90 [0x8d82242135e4e755a6b5808635999e7f0d426a5b1cc5373ba9e41a505484e21db2c3670c1058a16482982e082af776aa2c498bdcbb0ec1182bced9466f613dc,0x848c88ae298c35cff0311f90146a70f8b91997c23693cc8c67d8641d310fb1e229e363596a671f0440d88879b1088229a95eb052366c4be56dee361ba05823ee,0x73712e1f33a7130b35273e05f00d7ee4d1710d4fd82e0886bd772b10cbd97c2310ee08c4178703ac8c36d85b8b7109782cf2f1e4cc0dcbdb9aa670222e42a34d,0x1f9c]) (by decide+kernel)
def s19_d_6:=(s19d6_0++s19d6_1)
theorem s19_l_6:s19L6 s19_d_6:=(LA s19l6_0 s19l6_1)
def s19_x_6:=toC256 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:79=s19_d_6.length:=by decide+kernel
def s19_d_7:=s19s 15 [0xa11f8458fc3047e1be3f0d11f87e8fd63c7e16e3d0b71f981fec1f84e8f42747e82a3f703f]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=79) (nx:=s19_x_6) (s19h 280 41 [0x6a5aab3068a4557354e8cf13de8e314c571a49d9291c4b21c6377046a4106463842504ad09f6a9a4e8bac916657591f494d84d2741dfa37ad090f695cd243774,0x135561679d142a208d5ad82b8126c3bdd62762454ef154c51b29afe4b95e054bc8952233ef3510c54f271a5dc4ad02cef751bd4211b5f4ed4587322dbff90f1a,0x2a90c24717c24cb334cd7031b18f0ab9f04f4e9f25497b02ca90f5102b54a3465a11d6f06721c2ac0dde2ae]) s19_cfg s19_l_6 s19_n_6 rfl (by decide+kernel)
def s19_x_7:=toC256 s19_d_7
set_option maxHeartbeats 0 in
theorem s19_n_7:15=s19_d_7.length:=rfl
def s19_d_8:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nl:=15) (nx:=s19_x_7) (s19h 13 41 [0x1a4e9a836eeeefe5]) s19_cfg s19_l_7 s19_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T:Nat:=0x6f606f606f606f6
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xf000f000f000f00,3,[0,1],false):=mkSlice (w:=8) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccccccccccccccc,3,[3,0,2],true):=mkSlice (w:=2) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,3,[3,1,2],true):=mkSlice (w:=1) s20_B s2_B s2_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xf000f000f000f00,3,[0,1],false),(0xcccccccccccccccc,3,[3,0,2],true),(0x5555555555555555,3,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,4,16,32,64,0x80,0x200,0x400]
def s20_QM:List Nat:=[1,8,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (2,2)) else (1,1))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_5:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s20h 6 7 [0xb64]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:Nat:=0x6a6a6a6a6a6a6a6a
def s21_R:List Nat:=[0,1,2]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s21_B s0_B s0_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,32,64]
def s21_QM:List Nat:=[1,4,16,0x80]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 15 4 4 16 0x1111 0xffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in3 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [7]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:Nat:=0x3cec3cec3cec3cec
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s22_B s21_B s21_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s22_B s1_B s1_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s22_B s4_B s4_L (by decide+kernel)
theorem s22_s_3:SliceProp true s22_R s22_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s22_B s0_B s0_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
 · exact s22_s_3
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s22_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65539,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s22h 6 7 [0x1392]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T:Nat:=0xaac0aac0aac0aac0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s23_B s2_B s2_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[64,0x80,0x200,0x800,0x2000,0x8000]
def s23_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0xbebebebebebebebe
def s24_R:List Nat:=[0,1,2]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s24_B s0_B s0_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,4,8,16,32,0x80]
def s24_QM:List Nat:=[1,64]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 3 6 2 4 0x555 0xfff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in3 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [7]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:Nat:=0x6eff6a006eff6a
def s25_R:List Nat:=[0,1,2,3,4]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xcc000000cc,3,[0,2],false):=mkSlice (w:=2) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0xf0000000f00000,3,[0,1],false):=mkSlice (w:=20) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_2:SliceProp true s25_R s25_T (0x404040404040404,3,[3,4],false):=mkSlice (w:=2) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_3:SliceProp true s25_R s25_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s25_B s13_B s13_L (by decide+kernel)
theorem s25_s_4:SliceProp true s25_R s25_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s25_B s4_B s4_L (by decide+kernel)
theorem s25_s_5:SliceProp true s25_R s25_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_6:SliceProp true s25_R s25_T (0xff00ff00ff00ff,6,[4,0,1,2],false):=mkSlice (w:=0) s25_B s22_B s22_L (by decide+kernel)
theorem s25_s_7:SliceProp true s25_R s25_T (0xff000000ff,4,[0,1,2],false):=mkSlice (w:=0) s25_B s21_B s21_L (by decide+kernel)
theorem s25_s_8:SliceProp true s25_R s25_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_9:SliceProp true s25_R s25_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s25_B s3_B s3_L (by decide+kernel)
theorem s25_s_10:SliceProp true s25_R s25_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s25_B s9_B s9_L (by decide+kernel)
theorem s25_s_11:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s25_B s20_B s20_L (by decide+kernel)
theorem s25_s_12:SliceProp true s25_R s25_T (0xa0a0a0a0a0a0a0a0,3,[4,1,3],true):=mkSlice (w:=5) s25_B s2_B s2_L (by decide+kernel)
theorem s25_s_13:SliceProp true s25_R s25_T (0x303030303030303,3,[0,3,4],false):=mkSlice (w:=0) s25_B s9_B s9_L (by decide+kernel)
theorem s25_s_14:SliceProp true s25_R s25_T (0xf0f00000f0f0,4,[3,0,1],false):=mkSlice (w:=4) s25_B s24_B s24_L (by decide+kernel)
theorem s25_s_15:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[4,1,2,3],true):=mkSlice (w:=1) s25_B s23_B s23_L (by decide+kernel)
theorem s25_s_16:SliceProp true s25_R s25_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s25_B s9_B s9_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xcc000000cc,3,[0,2],false),(0xf0000000f00000,3,[0,1],false),(0x404040404040404,3,[3,4],false),(0x505050505050505,4,[1,3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xff00ff00ff00ff,6,[4,0,1,2],false),(0xff000000ff,4,[0,1,2],false),(0x4444444444444444,4,[2,3,4],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[4,1,3],true),(0x303030303030303,3,[0,3,4],false),(0xf0f00000f0f0,4,[3,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[4,1,2,3],true),(0x5050505050505050,3,[1,3,4],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
 · exact s25_s_2
 · exact s25_s_3
 · exact s25_s_4
 · exact s25_s_5
 · exact s25_s_6
 · exact s25_s_7
 · exact s25_s_8
 · exact s25_s_9
 · exact s25_s_10
 · exact s25_s_11
 · exact s25_s_12
 · exact s25_s_13
 · exact s25_s_14
 · exact s25_s_15
 · exact s25_s_16
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(1,0,2)]),(10,[]),(11,[]),(12,[]),(9,[]),(9,[(1,1,2)]),(9,[(1,0,3)]),(13,[]),(9,[(2,0,2)]),(14,[]),(9,[(2,1,2)]),(15,[]),(16,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,8,9,10,11,12,13,14,15,17,18,19,21,22],[0,2,4,7,16,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000]
def s25_QM:List Nat:=[1,4,16,0x80,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 22 22 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65540,5)) else (bif bt v 4 then (65539,5) else (14,5))) else (bif bt v 3 then (bif bt v 4 then (12,5) else (9,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (65538,4)) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (1,2) else (0,2)))
def s25s:=Packed.states g_in5 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [0x216b43061]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 2 25 [10]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
def s25_x_4:=toC256 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4:1=s25_d_4.length:=rfl
def s25_d_5:=s25s 4 [0x42d3180d2d0c6038e00832c84e856]
set_option maxHeartbeats 0 in
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nl:=1) (nx:=s25_x_4) (s25h 20 25 [0x1e0695c89b90a93ca]) s25_cfg s25_l_4 s25_n_4 rfl (by decide+kernel)
def s25_x_5:=toC256 s25_d_5
set_option maxHeartbeats 0 in
theorem s25_n_5:4=s25_d_5.length:=rfl
def s25_d_6:=s25s 23 [0x433204b43517a198bcc2c8964c602c98c05d301065d306d65d3691da18a827217a8272188bd0bc5e12017821c2f0450561060ba10417ba0fcd182e84345e283f,0x435204b]
set_option maxHeartbeats 0 in
theorem s25_l_6:LevelN true s25_T 6 s25_d_6:=levelStep_fast (nl:=4) (nx:=s25_x_5) (s25h 118 25 [0x94814bc36dc2d92b668148212274826e44110246ee457279441572f006d0294572019b48140da35268065d2052a148]) s25_cfg s25_l_5 s25_n_5 rfl (by decide+kernel)
def s25_x_6:=toC256 s25_d_6
set_option maxHeartbeats 0 in
theorem s25_n_6:23=s25_d_6.length:=rfl
def s25_d_7:=s25s 18 [0x3ac7e1163f2eb1f8968fc80ec80fc34476607b287e307e51a3f003f503e503f083e083f103f343f]
set_option maxHeartbeats 0 in
theorem s25_l_7:LevelN true s25_T 7 s25_d_7:=levelStep_fast (nl:=23) (nx:=s25_x_6) (s25h 178 25 [0x5eec43e6c90cc149183aa90a84fe4140a4f10fe0591fd232226ae782082268922488b884b491905ec0afde1bfc0bdc095f92b01d0534dc21cc9e4c0dc3993c98,0x6a91291125fac8c3897fc1de193c835f11127e3ac35f20a]) s25_cfg s25_l_6 s25_n_6 rfl (by decide+kernel)
def s25_x_7:=toC256 s25_d_7
set_option maxHeartbeats 0 in
theorem s25_n_7:18=s25_d_7.length:=rfl
def s25_d_8:=s25s 1 [31]
set_option maxHeartbeats 0 in
theorem s25_l_8:LevelN true s25_T 8 s25_d_8:=levelStep_fast (nl:=18) (nx:=s25_x_7) (s25h 18 25 [0xc933898cccd72798d]) s25_cfg s25_l_7 s25_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T:Nat:=0x1a1a1a1a1a1a1a1a
def s26_R:List Nat:=[0,1,2]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s26_B s0_B s0_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,8,16]
def s26_QM:List Nat:=[1,4,32,64,0x80]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 31 3 5 32 0x421 0x7fff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in3 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [7]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0x606060606060606
def s27_R:List Nat:=[0,1,2]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s27_B s0_B s0_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,4]
def s27_QM:List Nat:=[1,8,16,32,64,0x80]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 63 2 6 64 65 0xfff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in3 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [7]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 4 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T:Nat:=0x25a025a025a025a
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s28_B s26_B s26_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s28_B s27_B s27_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x3333333333333333,4,[0,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,16,64,0x200]
def s28_QM:List Nat:=[1,4,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 3 3 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65539,4)) else (65544,3)) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 3 [0x411e952c98b9417]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 6 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
def s28_x_3:=toC256 s28_d_3
set_option maxHeartbeats 0 in
theorem s28_n_3:3=s28_d_3.length:=rfl
def s28_d_4:=s28s 4 [0x40f91e8f9428f9a1f]
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=3) (nx:=s28_x_3) (s28h 11 6 [0xf26492]) s28_cfg s28_l_3 s28_n_3 rfl (by decide+kernel)
def s28_x_4:=toC256 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4:4=s28_d_4.length:=rfl
def s28_d_5:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nl:=4) (nx:=s28_x_4) (s28h 5 6 [0x1c6e]) s28_cfg s28_l_4 s28_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T:Nat:=0x8bf88bf88bf88bf8
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s29_B s2_B s2_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s29_B s9_B s9_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s29_QM:List Nat:=[1,2,4,0x400,0x1000,0x2000,0x4000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (0,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 1 [0xdf1f]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s29h 1 6 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:1=s29_d_4.length:=rfl
def s29_d_5:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=1) (nx:=s29_x_4) (s29h 3 6 [0xa6]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x25ace5a025ace5a
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xf000f000f000f00,3,[0,1,4],false):=mkSlice (w:=8) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_1:SliceProp true s30_R s30_T (0xff000000ff0000,3,[0,2],false):=mkSlice (w:=16) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_2:SliceProp true s30_R s30_T (0xcc000000cc0000,3,[0,2],false):=mkSlice (w:=18) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_3:SliceProp true s30_R s30_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_4:SliceProp true s30_R s30_T (0x8888888888888888,3,[4,2,3],true):=mkSlice (w:=3) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_5:SliceProp true s30_R s30_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s30_B s20_B s20_L (by decide+kernel)
theorem s30_s_6:SliceProp true s30_R s30_T (0x4444444444444444,3,[2,3,4],false):=mkSlice (w:=2) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_7:SliceProp true s30_R s30_T (0xffff0000ffff,6,[1,3,0,2],false):=mkSlice (w:=0) s30_B s29_B s29_L (by decide+kernel)
theorem s30_s_8:SliceProp true s30_R s30_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s30_B s28_B s28_L (by decide+kernel)
theorem s30_s_9:SliceProp true s30_R s30_T (0xf0f00000f0f0,3,[0,3,1],true):=mkSlice (w:=4) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_10:SliceProp true s30_R s30_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_11:SliceProp true s30_R s30_T (0xc0c0c0c0c0c0c0c0,3,[4,0,3],true):=mkSlice (w:=6) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_12:SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[4,0,3,1],true):=mkSlice (w:=4) s30_B s10_B s10_L (by decide+kernel)
theorem s30_s_13:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[4,2,1,3],true):=mkSlice (w:=1) s30_B s11_B s11_L (by decide+kernel)
theorem s30_s_14:SliceProp true s30_R s30_T (0x3333000033330000,4,[0,3,2],false):=mkSlice (w:=16) s30_B s26_B s26_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xf000f000f000f00,3,[0,1,4],false),(0xff000000ff0000,3,[0,2],false),(0xcc000000cc0000,3,[0,2],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0x8888888888888888,3,[4,2,3],true),(0xcccccccccccccccc,6,[0,2,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0xffff0000ffff,6,[1,3,0,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f00000f0f0,3,[0,3,1],true),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xc0c0c0c0c0c0c0c0,3,[4,0,3],true),(0xf0f0f0f0f0f0f0f0,4,[4,0,3,1],true),(0xaaaaaaaaaaaaaaaa,4,[4,2,1,3],true),(0x3333000033330000,4,[0,3,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s30_s_0
 · exact s30_s_1
 · exact s30_s_2
 · exact s30_s_3
 · exact s30_s_4
 · exact s30_s_5
 · exact s30_s_6
 · exact s30_s_7
 · exact s30_s_8
 · exact s30_s_9
 · exact s30_s_10
 · exact s30_s_11
 · exact s30_s_12
 · exact s30_s_13
 · exact s30_s_14
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(8,[(2,0,2)])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,6,9,10,11,14,15,17,19,20,22,25],[0,2,5,7,8,12,13,16,18,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,16,64,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x2000000]
def s30_QM:List Nat:=[1,4,32,0x80,0x100,0x1000,0x2000,0x10000,0x40000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 16 16 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65542,7) else (65538,7)) else (7,6)) else (65544,5)) else (bif bt v 4 then (65540,5) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (65537,5) else (17,5)) else (10,4))) else (bif bt v 2 then (65541,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_5:=s30s 4 [0x13a40aa10274aa13a47a5d1047a5a]
set_option maxHeartbeats 0 in
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s30h 12 19 [0x2e445f84e3e1d]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide+kernel)
def s30_x_5:=toC256 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5:4=s30_d_5.length:=rfl
def s30_d_6:=s30s 9 [0x203f0d11f84e8f540fc20fc40fc8f47e50a3f343f]
set_option maxHeartbeats 0 in
theorem s30_l_6:LevelN true s30_T 6 s30_d_6:=levelStep_fast (nl:=4) (nx:=s30_x_5) (s30h 101 19 [0x5a3390b0243b90b09dc1469390704b0830859bb900d0c717c92a7ab5d90ffb0ab52db1d9a359283e0409324d]) s30_cfg s30_l_5 s30_n_5 rfl (by decide+kernel)
def s30_x_6:=toC256 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6:9=s30_d_6.length:=rfl
def s30_d_7:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_7:LevelN true s30_T 7 s30_d_7:=levelStep_fast (nl:=9) (nx:=s30_x_6) (s30h 13 19 [0x39f6edaf2f7d5]) s30_cfg s30_l_6 s30_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T:Nat:=0x1aea1aea1aea1aea
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s31_B s15_B s15_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s31_B s7_B s7_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s31_B s26_B s26_L (by decide+kernel)
def s31_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x1000]
def s31_QM:List Nat:=[1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s31h 3 6 [18]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:Nat:=0x3ccfecc03ccfecc
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s32_B s0_B s0_L (by decide+kernel)
theorem s32_s_1:SliceProp true s32_R s32_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s32_B s1_B s1_L (by decide+kernel)
theorem s32_s_2:SliceProp true s32_R s32_T (0xf000f000f000f00,4,[0,1,4],false):=mkSlice (w:=8) s32_B s1_B s1_L (by decide+kernel)
theorem s32_s_3:SliceProp true s32_R s32_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s32_B s26_B s26_L (by decide+kernel)
theorem s32_s_4:SliceProp true s32_R s32_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s32_B s0_B s0_L (by decide+kernel)
theorem s32_s_5:SliceProp true s32_R s32_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s32_B s4_B s4_L (by decide+kernel)
theorem s32_s_6:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s32_B s22_B s22_L (by decide+kernel)
theorem s32_s_7:SliceProp true s32_R s32_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s32_B s31_B s31_L (by decide+kernel)
theorem s32_s_8:SliceProp true s32_R s32_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s32_B s9_B s9_L (by decide+kernel)
theorem s32_s_9:SliceProp true s32_R s32_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s32_B s26_B s26_L (by decide+kernel)
theorem s32_s_10:SliceProp true s32_R s32_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s32_B s21_B s21_L (by decide+kernel)
theorem s32_s_11:SliceProp true s32_R s32_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s32_B s9_B s9_L (by decide+kernel)
def s32_Z:List SliceD:=[(0x1100110011001100,3,[2,4],false),(0x3300330033003300,4,[0,2,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xa0a00000a0a0000,3,[1,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x505050505050505,4,[1,3,4],false),(0x5050505050505050,3,[1,3,4],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s32_s_0
 · exact s32_s_1
 · exact s32_s_2
 · exact s32_s_3
 · exact s32_s_4
 · exact s32_s_5
 · exact s32_s_6
 · exact s32_s_7
 · exact s32_s_8
 · exact s32_s_9
 · exact s32_s_10
 · exact s32_s_11
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,22,23,24,25],[0,1,4,5,8,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s32_QM:List Nat:=[1,2,16,32,0x100,0x10000,0x20000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 12 12 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65538,6) else (11,6)) else (65544,5)) else (65539,4)) else (bif bt v 3 then (8,4) else (7,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s32s:=Packed.states g_in5 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_5:=s32s 8 [0xb3a5de4e70b365b599705a5971f146977938a3437cb4b2a3e28d705a]
set_option maxHeartbeats 0 in
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s32h 31 15 [0x11e7ccb70c1b15cb4793f625787cb]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide+kernel)
def s32_x_5:=toC256 s32_d_5
set_option maxHeartbeats 0 in
theorem s32_n_5:8=s32_d_5.length:=rfl
def s32_d_6:=s32s 9 [0x508bcbbc5e5de3f0df1d8bf8fdc0eca347c6a63e883e]
set_option maxHeartbeats 0 in
theorem s32_l_6:LevelN true s32_T 6 s32_d_6:=levelStep_fast (nl:=8) (nx:=s32_x_5) (s32h 56 15 [0xe6c113890743092b887f31e0c9e9912d2f0a33436e6107e6]) s32_cfg s32_l_5 s32_n_5 rfl (by decide+kernel)
def s32_x_6:=toC256 s32_d_6
set_option maxHeartbeats 0 in
theorem s32_n_6:9=s32_d_6.length:=rfl
def s32_d_7:=s32s 1 [31]
set_option maxHeartbeats 0 in
theorem s32_l_7:LevelN true s32_T 7 s32_d_7:=levelStep_fast (nl:=9) (nx:=s32_x_6) (s32h 16 15 [0x885e8e54478d569]) s32_cfg s32_l_6 s32_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T:Nat:=0x8bf8fcf88bf8fcf8
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s33_B s21_B s21_L (by decide+kernel)
theorem s33_s_1:SliceProp true s33_R s33_T (0x5555555555555555,6,[2,1,3,4],false):=mkSlice (w:=0) s33_B s31_B s31_L (by decide+kernel)
theorem s33_s_2:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false):=mkSlice (w:=0) s33_B s16_B s16_L (by decide+kernel)
theorem s33_s_3:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s33_B s8_B s8_L (by decide+kernel)
theorem s33_s_4:SliceProp true s33_R s33_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s33_B s24_B s24_L (by decide+kernel)
theorem s33_s_5:SliceProp true s33_R s33_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s33_B s24_B s24_L (by decide+kernel)
theorem s33_s_6:SliceProp true s33_R s33_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s33_B s29_B s29_L (by decide+kernel)
def s33_Z:List SliceD:=[(0x2222222222222222,4,[2,3,4],false),(0x5555555555555555,6,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s33_s_0
 · exact s33_s_1
 · exact s33_s_2
 · exact s33_s_3
 · exact s33_s_4
 · exact s33_s_5
 · exact s33_s_6
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,19,20,21,22,23,24,25,27,31],[0,1,2,8,9,16,17,18,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def s33_QM:List Nat:=[1,2,4,0x100,0x200,0x10000,0x20000,0x40000,0x4000000,0x10000000,0x20000000,0x40000000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 7 7 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (65541,2)) else (0,1))
def s33s:=Packed.states g_in5 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_6:=s33s 1 [0x543e]
set_option maxHeartbeats 0 in
theorem s33_l_6:LevelN true s33_T 6 s33_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s33h 3 10 [0x149]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide+kernel)
def s33_x_6:=toC256 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6:1=s33_d_6.length:=rfl
def s33_d_7:=s33s 1 [31]
set_option maxHeartbeats 0 in
theorem s33_l_7:LevelN true s33_T 7 s33_d_7:=levelStep_fast (nl:=1) (nx:=s33_x_6) (s33h 11 10 [0xc5426e]) s33_cfg s33_l_6 s33_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T:Nat:=0xefe0efe0efe0efe
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s34_B s9_B s9_L (by decide+kernel)
def s34_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s34_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T:Nat:=0x2e002e002e002e
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
def s35_Z:List SliceD:=[]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=fun _ h=>by cases h
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide+kernel)
def s35_PM:List Nat:=[2,4,8,32]
def s35_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 3 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T:Nat:=0xaefeaefeaefeaefe
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
def s36_Z:List SliceD:=[]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=fun _ h=>by cases h
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide+kernel)
def s36_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s36_QM:List Nat:=[1,0x100,0x1000,0x4000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 3 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T:Nat:=0x2eff2e002eff2e
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0x8888888888888888,3,[4,2,3],true):=mkSlice (w:=3) s37_B s2_B s2_L (by decide+kernel)
theorem s37_s_1:SliceProp true s37_R s37_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s37_B s9_B s9_L (by decide+kernel)
theorem s37_s_2:SliceProp true s37_R s37_T (0x5555555555555555,4,[1,3,2,4],false):=mkSlice (w:=0) s37_B s18_B s18_L (by decide+kernel)
theorem s37_s_3:SliceProp true s37_R s37_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s37_B s35_B s35_L (by decide+kernel)
theorem s37_s_4:SliceProp true s37_R s37_T (0xffff0000ffff,4,[3,0,1,2],false):=mkSlice (w:=0) s37_B s36_B s36_L (by decide+kernel)
theorem s37_s_5:SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s37_B s34_B s34_L (by decide+kernel)
def s37_Z:List SliceD:=[(0x8888888888888888,3,[4,2,3],true),(0x3030303030303030,3,[0,3,4],false),(0x5555555555555555,4,[1,3,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xffff0000ffff,4,[3,0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s37_s_0
 · exact s37_s_1
 · exact s37_s_2
 · exact s37_s_3
 · exact s37_s_4
 · exact s37_s_5
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,6,7,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[2,4,8,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def s37_QM:List Nat:=[1,16,64,0x80,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 6 6 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (1,1))
def s37s:=Packed.states g_in5 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_5:=s37s 1 [31]
set_option maxHeartbeats 0 in
theorem s37_l_5:LevelN true s37_T 5 s37_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s37h 6 9 [0xa30a2]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T:Nat:=0xefa0efa0efa0efa
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s38_B s1_B s1_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s38_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_4:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 4 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T:Nat:=0x3efe3efe3efe3efe
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s39_B s1_B s1_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s39_s_0
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s39_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_4:=s39s 1 [15]
set_option maxHeartbeats 0 in
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 4 [0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T:Nat:=0x2aea2aea2aea2aea
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s40_B s9_B s9_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s40_s_0
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000]
def s40_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s40s:=Packed.states g_in4 g_bank 11
def s40h:=Packed.hints s40_code
def s40_d_3:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_3:LevelN true s40_T 3 s40_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 4 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def stop_T:Nat:=0x15503f70bfea3f60
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf0,3,[0,1],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x4444444400000000,3,[2,3],false):=mkSlice (w:=34) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x50500000,3,[1,3],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x4444000000000000,3,[2,3],false):=mkSlice (w:=50) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x30000000300000,3,[0,5],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x50505050,3,[1,3],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xf0000000f0,4,[5,0,1],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0x808080808080808,3,[3,4,5],false):=mkSlice (w:=3) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xcccc00000000,4,[3,0,2],false):=mkSlice (w:=34) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[5,1,4],true):=mkSlice (w:=13) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x555500005555,6,[5,3,2,1],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x33003300330033,6,[2,0,4,5],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x44440000,3,[2,3],false):=mkSlice (w:=18) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xcccccccc00000000,6,[3,4,2,0],false):=mkSlice (w:=34) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0x5050000050500000,4,[5,1,3],false):=mkSlice (w:=20) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x5050505050505050,4,[5,1,3],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,6,[3,2,1,4,5],false):=mkSlice (w:=1) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x5555000000000000,4,[2,3,1],false):=mkSlice (w:=48) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x444400000000,3,[2,3],false):=mkSlice (w:=34) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x5050,3,[1,3],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x5555555500000000,4,[2,3,1],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[4,1,5,0],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x202020202020202,3,[3,4,5],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xaaaa00000000,3,[3,2,1],false):=mkSlice (w:=33) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0x33000000330000,4,[2,0,5],false):=mkSlice (w:=16) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f0f0f0,6,[4,0,3,1],false):=mkSlice (w:=4) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[2,3,0,5],false):=mkSlice (w:=18) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x22002200220022,3,[2,4,5],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xcccccccc,6,[4,0,3,2],false):=mkSlice (w:=2) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0x3030000030300000,4,[3,0,5],false):=mkSlice (w:=20) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xf0f00000f0f00000,7,[1,3,0,5],false):=mkSlice (w:=20) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x505000005050,4,[5,1,3],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xcc000000cc000000,3,[5,2,0],true):=mkSlice (w:=26) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0x8800880088008800,3,[5,2,4],true):=mkSlice (w:=11) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x2222222222222222,4,[2,3,4,5],false):=mkSlice (w:=1) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xffff,6,[3,0,2,1],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xf0000000f0000000,3,[5,1,0],true):=mkSlice (w:=28) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff00ff,6,[4,2,0,1],false):=mkSlice (w:=0) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0x30003000300030,4,[0,5,4],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0x3333000033330000,5,[3,2,0,5],false):=mkSlice (w:=16) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0x55550000,4,[3,1,2],false):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xffff0000ffff,8,[5,3,0,2,1],false):=mkSlice (w:=0) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[3,4,2,0,5],false):=mkSlice (w:=2) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0x3030303030303030,5,[3,0,5,4],false):=mkSlice (w:=4) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xc0c00000c0c0000,3,[3,0,5],false):=mkSlice (w:=18) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x5555000055550000,6,[5,3,2,1],false):=mkSlice (w:=16) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xc0c0c0c0,3,[3,0,4],true):=mkSlice (w:=6) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xcccc,4,[3,0,2],false):=mkSlice (w:=2) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[3,2,1,4],false):=mkSlice (w:=33) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xa000a000a000a0,3,[5,1,4],true):=mkSlice (w:=5) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xc0c00000c0c00000,3,[5,3,0],true):=mkSlice (w:=22) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xaaaa,3,[3,2,1],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false):=mkSlice (w:=2) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0x4444,3,[2,3],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0x8888888888888888,4,[3,4,2,5],false):=mkSlice (w:=3) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xffffffff,8,[4,0,3,2,1],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xcccc0000,4,[0,2,3],false):=mkSlice (w:=18) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[2,4,1,0,5],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xaaaaaaaa,4,[4,3,2,1],false):=mkSlice (w:=1) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xcc00cc,3,[4,2,0],false):=mkSlice (w:=2) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[4,3,0,1,5],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xcc000000cc0000,3,[2,0,5],false):=mkSlice (w:=18) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0x555500000000,4,[2,3,1],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xff000000ff000000,4,[5,1,2,0],true):=mkSlice (w:=24) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[5,3,0,4],true):=mkSlice (w:=6) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x444400004444,3,[2,3],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67:SliceProp true stop_R stop_T (0x303030303030303,4,[3,0,4,5],false):=mkSlice (w:=0) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[3,2,1,0,5],false):=mkSlice (w:=16) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_69:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[2,4,1,5],false):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_70:SliceProp true stop_R stop_T (0x5555,4,[3,1,2],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_71:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[2,4,0,5],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf0,3,[0,1],false),(0x4444444400000000,3,[2,3],false),(0x50500000,3,[1,3],false),(0x4444000000000000,3,[2,3],false),(0x30000000300000,3,[0,5],false),(0x50505050,3,[1,3],false),(0xf0000000f0,4,[5,0,1],false),(0x808080808080808,3,[3,4,5],false),(0xcccc00000000,4,[3,0,2],false),(0xa000a000a000a000,3,[5,1,4],true),(0x555500005555,6,[5,3,2,1],false),(0x33003300330033,6,[2,0,4,5],false),(0x44440000,3,[2,3],false),(0xcccccccc00000000,6,[3,4,2,0],false),(0x5050000050500000,4,[5,1,3],false),(0x5050505050505050,4,[5,1,3],false),(0xaaaaaaaaaaaaaaaa,6,[3,2,1,4,5],false),(0x5555000000000000,4,[2,3,1],false),(0x444400000000,3,[2,3],false),(0x5050,3,[1,3],false),(0x5555555500000000,4,[2,3,1],false),(0xf000f000f000f0,7,[4,1,5,0],false),(0x202020202020202,3,[3,4,5],false),(0xaaaa00000000,3,[3,2,1],false),(0x33000000330000,4,[2,0,5],false),(0xf0f0f0f0,6,[4,0,3,1],false),(0xcccc0000cccc0000,6,[2,3,0,5],false),(0x22002200220022,3,[2,4,5],false),(0xcccccccc,6,[4,0,3,2],false),(0x3030000030300000,4,[3,0,5],false),(0xf0f00000f0f00000,7,[1,3,0,5],false),(0x505000005050,4,[5,1,3],false),(0xcc000000cc000000,3,[5,2,0],true),(0x8800880088008800,3,[5,2,4],true),(0x2222222222222222,4,[2,3,4,5],false),(0xffff,6,[3,0,2,1],false),(0xf0000000f0000000,3,[5,1,0],true),(0xff00ff,6,[4,2,0,1],false),(0x30003000300030,4,[0,5,4],false),(0x3333000033330000,5,[3,2,0,5],false),(0x55550000,4,[3,1,2],false),(0xffff0000ffff,8,[5,3,0,2,1],false),(0xcccccccccccccccc,8,[3,4,2,0,5],false),(0x3030303030303030,5,[3,0,5,4],false),(0xc0c00000c0c0000,3,[3,0,5],false),(0x5555000055550000,6,[5,3,2,1],false),(0xc0c0c0c0,3,[3,0,4],true),(0xcccc,4,[3,0,2],false),(0xaaaaaaaa00000000,4,[3,2,1,4],false),(0xa000a000a000a0,3,[5,1,4],true),(0xc0c00000c0c00000,3,[5,3,0],true),(0xaaaa,3,[3,2,1],false),(0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false),(0x4444,3,[2,3],false),(0x8888888888888888,4,[3,4,2,5],false),(0xffffffff,8,[4,0,3,2,1],false),(0xcccc0000,4,[0,2,3],false),(0xff00ff00ff00ff,9,[2,4,1,0,5],false),(0xaaaaaaaa,4,[4,3,2,1],false),(0xcc00cc,3,[4,2,0],false),(0xf0f0f0f0f0f0f0f0,9,[4,3,0,1,5],false),(0xcc000000cc0000,3,[2,0,5],false),(0x555500000000,4,[2,3,1],false),(0xff000000ff000000,4,[5,1,2,0],true),(0xc0c0c0c0c0c0c0c0,4,[5,3,0,4],true),(0x444400004444,3,[2,3],false),(0x303000003030000,3,[3,0,5],false),(0x303030303030303,4,[3,0,4,5],false),(0xffff0000ffff0000,9,[3,2,1,0,5],false),(0xaa00aa00aa00aa,4,[2,4,1,5],false),(0x5555,4,[3,1,2],false),(0xcc00cc00cc00cc,4,[2,4,0,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
 · exact stop_s_58
 · exact stop_s_59
 · exact stop_s_60
 · exact stop_s_61
 · exact stop_s_62
 · exact stop_s_63
 · exact stop_s_64
 · exact stop_s_65
 · exact stop_s_66
 · exact stop_s_67
 · exact stop_s_68
 · exact stop_s_69
 · exact stop_s_70
 · exact stop_s_71
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(11,[(0,1,2)]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[(0,0,3)]),(22,[]),(23,[]),(21,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(21,[(3,2,3)]),(41,[(0,3,4)]),(21,[(1,1,3)]),(30,[(1,1,2)]),(42,[]),(30,[(1,0,2)]),(42,[(0,1,3)]),(42,[(1,0,3)]),(21,[(3,0,3)]),(43,[]),(11,[(2,1,3)]),(44,[]),(45,[]),(46,[]),(21,[(1,2,3)]),(21,[(3,1,3)]),(41,[]),(21,[(1,1,2)]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(11,[(0,1,3)]),(52,[]),(41,[(3,1,4)]),(42,[(1,0,3),(0,1,3)]),(53,[]),(54,[]),(42,[(2,2,3)]),(55,[]),(11,[(0,1,2),(3,4,0)]),(41,[(2,3,4)]),(56,[]),(57,[(0,1,3)]),(58,[]),(37,[(3,0,2)]),(42,[(3,0,2)]),(59,[]),(30,[(1,0,3)]),(60,[(0,0,2)]),(60,[(3,2,3)]),(61,[]),(13,[(3,0,2)]),(62,[]),(41,[(1,1,2)]),(63,[]),(60,[(0,0,2),(1,2,3)]),(60,[(3,2,3),(0,0,2)]),(60,[(0,0,2),(3,5,3)]),(64,[]),(65,[]),(60,[(3,2,3),(1,5,4)]),(41,[(3,2,3)]),(42,[(2,2,3),(0,1,3)]),(60,[(1,2,3)]),(60,[(0,0,2),(1,5,3)]),(60,[(2,3,4)]),(66,[]),(55,[(3,0,1)]),(60,[(2,2,4)]),(67,[]),(68,[(1,0,3)]),(60,[(1,2,4)]),(60,[(0,0,2),(1,3,4)]),(60,[(1,3,4)]),(21,[(0,0,3),(3,1,3)]),(57,[(2,3,4)]),(57,[(1,2,3),(0,1,3)]),(60,[(0,2,0),(3,5,3),(1,6,4)]),(60,[(2,3,4),(0,0,2)]),(57,[(1,3,4)]),(30,[(2,0,2)]),(60,[]),(60,[(1,2,1),(0,2,0),(2,3,5)]),(30,[(1,1,3)]),(60,[(0,2,3)]),(68,[(2,2,3)]),(41,[(0,3,4),(1,5,0)]),(57,[(0,1,3),(1,5,2)]),(60,[(3,2,3),(1,5,4),(0,2,0)]),(11,[(2,1,3),(0,1,2)]),(57,[(1,3,4),(0,1,3)]),(69,[]),(13,[(0,0,2)]),(68,[(1,3,4)]),(60,[(2,2,3)]),(41,[(0,3,4),(1,0,4)]),(57,[(0,1,3),(2,3,4)]),(60,[(1,3,4),(2,5,2)]),(68,[(2,1,3),(0,5,2)]),(60,[(0,0,2),(1,1,2)]),(57,[]),(28,[(3,2,3)]),(70,[]),(60,[(1,2,1),(0,2,0),(3,6,5)]),(57,[(3,1,3)]),(57,[(1,2,3)]),(57,[(0,1,3),(3,5,0)]),(41,[(1,0,4)]),(57,[(1,2,4),(0,1,3)]),(60,[(1,2,3),(0,5,0)]),(57,[(3,1,3),(0,1,3)]),(68,[(3,0,2),(1,5,3)]),(68,[]),(68,[(3,0,2)]),(42,[(1,2,3)]),(71,[]),(41,[(1,1,2),(1,5,0)]),(57,[(1,2,4)]),(60,[(1,1,2)]),(68,[(1,0,4)]),(57,[(3,2,3)]),(42,[(1,0,2)]),(13,[(1,0,2)]),(68,[(2,2,3),(1,5,4)]),(21,[(1,1,2),(0,4,3)]),(57,[(2,1,3)]),(42,[(2,0,3)]),(60,[(1,1,2),(0,5,3)]),(57,[(0,1,3),(3,2,3)]),(60,[(0,2,0),(1,5,3),(3,5,3)]),(68,[(1,0,3),(3,5,2)]),(68,[(2,2,4)]),(60,[(1,2,1),(0,2,0),(1,3,5)]),(60,[(1,1,2),(3,5,3)]),(41,[(1,1,2),(0,5,4)]),(57,[(2,1,4)]),(60,[(1,2,3),(1,5,4)]),(21,[(3,2,3),(3,0,3)]),(41,[(1,0,4),(0,5,3)]),(60,[(1,3,4),(2,2,4)]),(68,[(3,0,4)]),(42,[(0,0,2)]),(60,[(1,2,1),(0,2,0),(0,3,5)]),(68,[(0,2,4)]),(60,[(0,0,2),(1,5,1)]),(21,[(3,2,3),(1,4,1)]),(41,[(3,0,3)]),(60,[(2,2,4),(1,5,3)]),(60,[(1,2,3),(2,5,4)]),(60,[(1,2,1),(0,2,0),(1,6,3)]),(60,[(1,1,2),(3,2,3)]),(68,[(2,2,3),(3,5,4)]),(60,[(2,3,4),(1,5,2)]),(60,[(1,2,3),(1,1,2)]),(60,[(1,2,3),(1,2,1),(0,2,0)]),(21,[(1,1,3),(2,4,2)]),(41,[(1,0,4),(3,2,3)]),(60,[(1,2,1),(0,2,0),(3,6,3)]),(41,[(1,0,4),(2,5,1)]),(57,[(0,1,3),(3,5,2)]),(68,[(3,3,4)]),(60,[(3,2,3),(1,2,1),(0,2,0)]),(57,[(2,3,4),(3,1,3)]),(57,[(3,1,3),(1,3,4)]),(68,[(1,0,3),(0,5,2)]),(60,[(1,1,2),(2,5,4)]),(57,[(1,2,4),(2,5,3)]),(57,[(0,3,1),(3,5,3),(1,6,4)]),(60,[(1,1,2),(1,5,4)]),(41,[(1,1,2),(1,0,4)]),(60,[(1,1,2),(1,5,3)]),(60,[(1,1,2),(2,5,3)]),(60,[(1,2,1),(0,2,0),(3,3,5)]),(60,[(2,3,4),(1,1,2)]),(41,[(1,0,1)]),(60,[(1,2,1),(0,2,0),(1,5,4)]),(60,[(1,1,2),(1,3,4)]),(68,[(2,1,3)]),(37,[(3,2,3)]),(30,[(1,0,2),(2,4,1)]),(57,[(1,2,4),(0,5,3)]),(60,[(0,2,0),(3,5,3),(1,6,4),(1,5,3)]),(60,[(2,2,4),(1,5,1)]),(57,[(1,3,4),(0,5,1)]),(68,[(2,1,3),(0,5,0)]),(57,[(0,3,1),(3,5,0),(3,5,3)]),(60,[(0,2,0),(1,3,4),(3,5,6)]),(68,[(1,2,3)]),(57,[(1,2,3),(0,5,1)]),(60,[(3,2,3),(3,5,0)]),(60,[(1,2,1),(0,2,0),(1,3,4)]),(68,[(3,0,2),(2,1,3)]),(60,[(1,2,1),(0,2,0),(2,5,4)]),(57,[(2,1,2)]),(30,[(1,1,2),(2,4,0)]),(60,[(1,2,1),(0,2,0),(3,6,5),(1,7,4)]),(57,[(3,1,3),(1,2,3)]),(68,[(2,1,3),(2,5,2)]),(68,[(2,1,3),(2,5,0)]),(68,[(3,3,1),(0,5,2),(1,6,3)]),(60,[(1,2,1),(0,2,0),(1,6,3),(0,7,5)]),(57,[(2,1,4),(3,5,3)]),(57,[(1,1,3)]),(60,[(1,2,4),(0,5,0)]),(60,[(1,2,1),(0,2,0),(3,6,3),(1,7,4)]),(57,[(1,3,4),(2,5,1)]),(57,[(1,2,3),(1,5,4)]),(60,[(1,2,1),(0,2,0),(2,3,4)]),(57,[(1,2,4),(3,1,3)]),(60,[(2,2,3),(1,5,1)]),(60,[(3,2,3),(1,5,4),(1,2,1)]),(60,[(1,2,1),(0,2,0),(2,3,5),(1,7,6)]),(68,[(2,0,3)]),(68,[(3,3,1),(0,5,2),(1,6,4)]),(57,[(1,1,4)]),(68,[(3,0,2),(1,0,3)]),(60,[(1,1,2),(0,5,0)]),(60,[(3,2,3),(1,5,4),(1,2,1),(0,2,0)]),(57,[(2,3,4),(1,5,2)]),(60,[(1,2,1),(0,2,0),(0,3,5),(1,3,5)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,6,3)]),(21,[(3,2,3),(1,1,2)]),(57,[(1,2,3),(2,5,1)]),(57,[(3,2,3),(3,1,3)]),(57,[(2,1,4),(1,3,4)]),(57,[(1,3,2),(0,3,1),(3,6,0)]),(57,[(1,2,3),(2,5,4)]),(68,[(1,3,0),(2,2,5),(1,6,3)]),(57,[(2,3,4),(1,3,4)]),(57,[(1,3,2),(0,3,1),(2,5,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(2,7,5)]),(60,[(0,2,3),(1,5,1)]),(60,[(1,2,1),(0,2,0),(1,3,4),(0,5,7)]),(57,[(1,2,4),(2,3,4)]),(60,[(1,2,1),(1,3,4),(0,5,6)]),(60,[(1,2,1),(0,3,5),(1,3,5)]),(60,[(1,2,1),(2,3,5),(2,5,4)]),(60,[(1,2,1),(0,2,0),(1,3,5),(2,7,4)]),(57,[(2,1,4),(1,2,4)]),(60,[(1,2,1),(3,3,5),(2,6,4)]),(60,[(2,2,4),(1,5,1),(3,3,6)]),(60,[(1,2,1),(1,3,4),(3,2,6)]),(68,[(3,3,1),(0,5,2),(2,5,0)]),(60,[(1,2,1),(1,3,5),(2,6,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,6,5)]),(60,[(1,2,1),(0,2,0),(3,6,5),(1,7,4),(3,6,8)]),(57,[(3,2,3),(1,5,4)]),(60,[(1,2,1),(2,3,5),(1,6,4)]),(60,[(1,2,1),(0,2,0),(2,3,5),(2,5,4)]),(60,[(1,2,1),(0,2,0),(2,3,5),(1,7,4)]),(60,[(1,2,1),(0,2,0),(1,5,4),(3,6,7)]),(42,[(2,0,2)]),(60,[(1,2,1),(0,3,5),(2,5,4)]),(60,[(1,2,1),(0,3,5),(1,3,5),(2,7,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(1,3,5)]),(68,[(0,0,2)]),(60,[(1,2,1),(0,2,0),(0,3,5),(2,5,4)]),(68,[(2,0,4)]),(57,[(3,1,3),(1,5,4)]),(57,[(2,1,4),(1,5,3)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,3,5)]),(60,[(1,2,1),(0,2,0),(0,3,5),(1,3,5),(2,8,4)]),(68,[(3,3,1),(0,5,2),(1,6,3),(1,6,4)]),(60,[(1,2,1),(3,3,5),(1,3,4)]),(60,[(1,2,1),(1,3,4),(2,5,4)]),(60,[(1,2,1),(2,5,4),(1,6,3)]),(57,[(1,3,2),(2,3,1),(2,5,4)]),(60,[(1,2,1),(0,2,0),(3,6,5),(1,7,4),(1,6,3)]),(60,[(1,2,1),(0,2,0),(2,5,4),(1,7,3)]),(68,[(1,0,3),(2,0,3)]),(57,[(1,2,4),(3,3,5),(2,1,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,7,5),(1,8,4)]),(57,[(1,2,4),(2,1,4),(3,6,3)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,7,5)]),(57,[(3,2,3),(2,5,4)]),(60,[(1,2,1),(0,2,0),(3,3,5),(2,7,4)]),(60,[(1,2,1),(0,2,0),(3,3,5),(1,3,4)]),(60,[(1,2,1),(0,2,0),(1,3,4),(2,5,4)]),(42,[(3,0,2),(2,0,2)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[5,6,8,9,10,11,12,13,17,19,21,22,23,24,25,26,27,28,29,31,36,37,38,40,41,42,43,44,45,52,54,56,58,60],[0,1,2,3,4,7,14,15,16,18,20,30,32,33,34,35,39,46,47,48,49,50,51,53,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,0x80,0x4000,0x8000,0x10000,0x40000,0x100000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x8000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 314 314 0x3fffffff 34 30 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (96,11) else (78,11)) else (81,10)) else (bif bt v 9 then (72,10) else (71,10))) else (bif bt v 8 then (bif bt v 9 then (70,10) else (69,10)) else (bif bt v 9 then (67,10) else (59,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (57,10) else (55,10)) else (bif bt v 9 then (53,10) else (41,10))) else (bif bt v 8 then (65,9) else (62,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (58,9) else (56,9)) else (bif bt v 8 then (54,9) else (52,9))) else (bif bt v 7 then (bif bt v 8 then (51,9) else (50,9)) else (bif bt v 8 then (49,9) else (48,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (47,9) else (46,9)) else (bif bt v 8 then (43,9) else (42,9))) else (bif bt v 7 then (bif bt v 8 then (38,9) else (37,9)) else (bif bt v 8 then (36,9) else (23,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (21,9) else (18,9)) else (bif bt v 8 then (17,9) else (8,9))) else (bif bt v 7 then (bif bt v 8 then (5,9) else (4,9)) else (44,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (40,8) else (39,8)) else (bif bt v 7 then (35,8) else (34,8))) else (bif bt v 6 then (bif bt v 7 then (33,8) else (32,8)) else (bif bt v 7 then (30,8) else (28,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (27,8) else (26,8)) else (bif bt v 7 then (25,8) else (22,8))) else (bif bt v 6 then (bif bt v 7 then (15,8) else (11,8)) else (bif bt v 7 then (9,8) else (6,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65544,7) else (31,7)) else (bif bt v 6 then (29,7) else (20,7))) else (bif bt v 5 then (bif bt v 6 then (16,7) else (14,7)) else (bif bt v 6 then (13,7) else (3,7)))) else (bif bt v 4 then (bif bt v 5 then (65542,6) else (65541,6)) else (bif bt v 5 then (65540,6) else (65538,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (19,6) else (12,6)) else (bif bt v 5 then (10,6) else (7,6))) else (bif bt v 4 then (65539,5) else (65537,5))) else (bif bt v 3 then (65543,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 1 [0x8d36d084900]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 317 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:1=stop_d_3.length:=rfl
def stop_d_4:=stops 19 [0x36804248266a0109065033040af248021c84241908a0103122a414020b68648280b686384a104804374833142f1001940cc50906400a122f10c9008894241920,0x1dd0400bcd20cd40905ca034021243b482804258920081fe49e24011a6da1010050023421b7924202]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=1) (nx:=stop_x_3) (stoph 16 317 [0x3a08b304ca6a34ef976d0b4]) stop_cfg stop_l_3 stop_n_3 rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:19=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 314 314 19 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=19) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x410a1249e390a21e9e392e14ec01042822600c24053b7a009214f478e458483192b0a760082120df8e92472446888ba0072000c50e13b39000c53a021201f924,0x4113001aa9014249005ea9214a9d802405001b89c853b124804933140019128050bc400644b008894001912c0509064490142f10019221112800324570a002f5,0x342123349062453a490b6863a6804241921246ea5cd016d2d477a101ce91662418421038e0799c59891a0c84142094373c4a10480380a00373318a540087e911,2]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 95 317 [0xaa026ad28061a49c63a09a0aedacf52d2dabd9cb41d15e2550130532d2d0a2985a49c620a7bb46719e311b50d0b6a5a8b4b6a1a3bccfa9743ca4ded]) (by decide+kernel)
def stopd5_1:=stops 40 [0xa9404242da1928a010906482804240832c0d02120c90500848324410100441480205782789004041ae7812006ea74d016d007284240020524a049e1ca11a488d,0x4802057bc449004377008920cc102bc022502804241912c0102bc92248330424190808302483240103fc0224802620c3628408a84c41920093b1064802120c48,0x92808d36d08010608d086de08029011a10919811a101097a1838e0898048845420200900468e7888a83147a21863282342057bc0ca104684781af290103ff106,0x127120090042588e8a01093c490212797]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 104 322 [0xd341404d7e6504c593c1285f33428b3300c76f6669686d4b632d10c14cb41348fa914ea5a169f53ec2d8cb434030d0b414c2968a625ec2db43404ded96d00c34,0x152d81434]) (by decide+kernel)
def stopd5_2:=stops 40 [0x10c084801baa51402120088eb050080091524a0105b4024940212017960081fe480240103fc90200b034084805e580202001ae90049c08006bac140212002960,0x2418c2434010739e3989065084049c088352029116d00760769c0071000c51993b082c00629d01055c006ba4822a100224802620d739023a001ae9221c84240,0x6a048321398905c993982bc91934090619b484a4c9063246049060c74868020ef0c90d0241831d21a048360485a120c18e90847920c64920c10274d00ef0c71d,0xa049105ca43989063794273120c18e84e]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 63 332 [0x13b5d30132d44025d3116a2d8cb59dd33a41d103934d10c34d0c6709826a0125b709db94cff904c532d2d3fe4343475db65]) (by decide+kernel)
def stopd5_3:=stops 21 [0x484bdc911a5ee90919a3ba0801c1421120090d09c4802424b10639d3409623a47020ef0e7484702f41ce908e041ae708e0ef0e738f32cf864484d00ef0c8921,0x1220f0813a477411799e3401000e748681243b3a6808b920090d00ff2401216822e480242d03fc90]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 18 332 [0x7414fc58cff9a8681e8053f3b6dbb65]) (by decide+kernel)
def stop_d_5:=((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3))
def stop_x_5:=toC256 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:141=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 314 314 141 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=141) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x1c07e48821e23a009412384006704007bf249c8005188488772002122001847e4a891c00833b900107928e9c801d45002d09cc5227600921401f8e63800464ea,0xe418a5c9c001c2770888400733a001c276727400ec8800314ec08080070a5810100fc92048848025801e7e3987447401241d11e1cc10006fc914474003250102,0x907a95a38107a9ca183d511d208307a9d248e08019a22200f1da1917e3e444431760837e3e74720075088ba2d4314384bd]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 175 317 [0xee5d0b4dc4be92dda00983a6d9e5376dba88d04eabc113a7248ad7441df20dae83a41868e8861bce09ded30c2ee53bce8d0e712e78c47a8c4913a0cf51d0d782,0x3413154755436a241a084841a350a1e0ceea17e6298499bba8c1925a448533066a63c62282981ae86f6fb3]) (by decide+kernel)
def stopd6_1:=stops 40 [0x1cc38404a71010c55ac2952748440083a8e098803a8110181c2948200403852988480104a4900fc76ad1800c75800c8bf2522220031d608006fc94c42418e9,0x2960010790c58c000843167400672c29d8d55850018cb0a003396020bd33561c007708d8a2b4708d94e23618ab08711b2ad808d95a5000419cc2b200b1dc6f61,0x166800672c3800ce581000a4316041c0106581000642960408700852c08c00218b000518841960e00210658003084]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 139 322 [0xbce8b437473a10f3af506826350a43ce30d1d45a0e9d52ec62e7e75682e71d2d3aa75e654861cda6548842a9688135e857056d5304cb6d04c989b413405425a8,0xe820112b913a1b6d4b476dd41b5d0742d10c353]) (by decide+kernel)
def stopd6_2:=stops 40 [0x878864474878820c74878883c7614ec01524850244018cb0117c99ab090033560e040105580032242560200190959e0019ab0913ab0702355606446cac0418d9,0x14600056d24280056ce628c0018490a303c7614ac00e62800674e60033a20ea29d800c1a4850006a9cc505afb00490a002fb3985afb003b090654748e0f10472,0x3614ec012437d2800ce1c5092ce62800306aa5453b000c95140018c24570a003c86140078325242800f18492e140067140019273]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 182 324 [0xf51d0cc910c67a8ec633c60888130f794849d550632d03de5020d0550531d00c5710836009881f51d00c1a80996c616d35e25196a120e290d4e8881b68da3a0a,0x46db188d960ce26700c36a2408100986820a1b50d10aa3aaf07415e418e8744d4744e]) (by decide+kernel)
def stopd6_3:=stops 40 [0x428c0f1c850824b937317cdc47d2822660f1280027c6d506280371cc52a003a8a089803a8a124803b877fb003b0a001b3309214ec00c24853d00398a7a006126,0x25c2800f2085001e5a7490a003c5ea921400783552429d801e490a0718031ae14006314005ea731460016952428c112402485112401cc518000d5490a30ec012,0x2889600c6288960092d0637d2800c637d280092d0628016a4e62800306aa4453b000c911400185bd22280035e480a000c89202800322488a071803c8]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 241 325 [0x853bcd2bc10916735782459cd5e2429de695e08671a825aaf08b9895ea2074132d18c74031215f180982bc62bcda86c6144e895e8674af0406826144140d0d1d,0xa1a81899e3059cd10282d31250474c611d255eed24e4a61899c4020bda2424b4830132ce60851829a34b510a305346c6143630a02750d00c295738c40809aaf4,0x638242550da9a3330caa168ce]) (by decide+kernel)
def stopd6_4:=stops 40 [0x8a00381398a1bf80398a54007114113007114003661aa9214249007314249001aa9314ec02624880a7600920ef94ec012429d8006aa48510f401cc1965092ce6,0x91251e8d1e3b0a10496250dcc9729510fcf3282261aa7894a9d8f1286e25a943890072143870072145ab298a0024d1b5418854a10980418a1c280398e0ca0039,0x23c00518841823c7001083047800c210a08f0020f21811ec000843023fa003386dc006109505f8db803b86df2063ac3b6a0034950ef468e6cc00d0644a412341,0]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 196 329 [0x682a98cd980ab642b4f19c602ad84e88153caf0152d50155c51cc0a1b50d0152d4338c36a63802a9867579682e82a795f688674af40682a5848b79abea1a520c,0x56f1680a7610c056f16a40a9c62015aceefe0ace480158c06fc82af844156c5a3519c154c202a781dd31c0159d531c0158d50158cc182ea57c63ccc402af95f,0x61a9de745a1ba39d0879d7a95a6ee8af00547227e628c]) (by decide+kernel)
def stopd6_5:=stops 40 [0x7424f00755ce800f21973a0033ba303c760010b5a670e2fd107317e86107514b800c212a1011089e75080851883987080883984043083a840441e3b1134574ad,0x5be01d47001e80941c60020250703cc01d43c22e200ee0020e2cce1c1e620e60f30c20ea601e620ec1b94512b471c002122380041e4a0e300021280bf1710077,0x2e008067303d00ec1c1e653079862a804038b3387079c03983cc3403a98079c03b0707994e1e618ab601e6568e3802024400]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 171 348 [0xab89b68ef539ccf90281bce88ca04c183ce818b9c4683cfdfa8c4cf04ee88ca1dea244655e843509a7382108550d4018ad36a24223331a0e78c47386e0aa13a,0x54e734b434d10c379ea2004d2bf9cdaa09ead33e45515bcf186a8c357386a76a027ce368267cb38]) (by decide+kernel)
def stopd6_6:=stops 40 [0xc765c00209450e1330020ce1bb0020ea1176000425022e0041d5098001094300e310790cb8c041e43210010592a08d0020ce1cf041cc17f080084aae003d010c,0x41cc38bfc41cc0040739d588308bc94660018422520906108928002115e4a33000c210ab80041e2515304cc0083c860dd801079282531078ec840041e4a3d083,0x209a8039915e117709154bb3030020ea3010020ea0d984004255e80080e74aa17a00212a4530020ce1c25220e61331c00420c386ec0084887420021221de8]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 166 349 [0x9d08d4234b54085515b52a855101b8026ad00c2820b506e082d2a84374246e08134b52102696a42670e748dc674883948d2a8dd020d4240909106215ce06d4e7,0x472439c2a8dd026ceea35e6e1ce20483]) (by decide+kernel)
def stopd6_7:=stops 40 [0x8d7818cb781af1d2f03223a42620c74842418e9781851d209e063a420859e3b1e5e2b7c3c2b580b9bc33423583c33490b697b402123d5a04247a84135040124,0x41278568468200668424f0ed08d3800cf08d0808021a38100f8928e01f0e71cf051ca3813c39590e78730e17378638468e78638410b0c75327818ea1737818cb,0x2c42002c83207400b21800314b1dd1820200594c68101002cb20411d04012c6810016498494e003a8204982009]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 159 351 [0x30d41ba8aa16d8813153f156caa188d20c4836a23448969e0c40851a618680ab4830a8a8a0196a30c468bc319eada868810890344081073829822a281b0422ba,0x2d122976d039e51c9139e40e79139e4e790b50a0919420ee33c2a5501]) (by decide+kernel)
def stopd6_8:=stops 40 [0xa2060801d2084bcad1bd0400ed8c03e1da101000db4b02020010292120048a769216d0076d00848024a4807c3b43dc9003b5a0424012508909004b024e040121,0x813c3c3b023017378860468460f10c1470800e60f908c0021811808d9d8d023000921c6078ec081ae28f4081ae5b049c08026071a28ad080050a2a185320801d,0x5c0819a010c093801e492e1c00675c08002a50cb81000a43095420039823012f3b02300f33b051c27800920a38460012460536f0ec08f2f1d]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 188 359 [0x318af1dc4338257809822bc130428030a686a233196d474031dc4ea92dda04983a6d937748d8a6250d8c9bb88a8d8a6c9da6edda0cf376ed6794ddb6c4315b6c,0x8c6767406ea2154674ce0ef18cf188101b10ec86239c482632d8c578ce739a1a8b514332d352121129e7e7355434241129074b415a225]) (by decide+kernel)
def stopd6_9:=stops 40 [0x802057820091040af78730408712f3a820438949d41f21021c02141021c46cea0dd0877401280825e78ecb87001e432e0438f008612a840cd009212a84007924,0x131063a02620c292809380064882620c753408080065802120c740424083250d02000c91042418ea08f030a4a020278192828f0800ce0815e700244102bc1004,0x250103fc00648823c0c89280815e011241982000c894808302003225802120c89280815e01124410022bc946608003214106040064882079863a824e001852c0,0x103fc006bcb004c41af]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 225 363 [0xc34831138cb410b6fba85568152098cb6a14670d45a83440532d0473a755e5a504c032d74281ac19ce0ed4779d0683ac188104ce06d4672d8213606d434101b0,0x802642681968510c671d310688265a514cb4a49d428126ad10c34cb6a7b02816a5a81968865a58ce70670de7420744c65a224d1b8c28a36d0a0196858c6741b8,0x1196]) (by decide+kernel)
def stopd6_10:=stops 40 [0xc31d410c1431d41bae80064a1e06907504bbc0c750417378190a08d08f0321451e0030b7a14886185bcea28f08003214102bde0648820578016f48823c0d7928,0x78630468e78730e7920e60971cf0e61cf201cc38e3c39873c0a939837473c39820e782924083813c49020e1737883046841cf1060825e18ea0f9080032141046,0x454200149208a840073041c0807c59280404012408381000a959020e040052c010700f893500800e64039e1cc37e39e1cc39e0a39070278720e17378630468e]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 180 383 [0x421a25320186f3d43411a80de7e7342d248306d7479ed8c4ce84d241b5d60c139f9c115439e45324cd100265a7a4814447ea5b52d0292ea126168862b5d02a2d,0xa315e026009881d44e5db602eabedabed86ed9415f6c74b606d4351a06d4b6514685be0c10157ae743a06d4]) (by decide+kernel)
def stopd6_11:=stops 40 [0x1c25e73041c1e6730e3800c1d261c7078c024c1070949cc38e000a949820e113009307c841c0106083846ce60838c14e61c71d0049837473a0092099841c0106,0x4b021200292808d00f1165060849e1d811a10022ca0c11a10dbc021c11a02019c11a70019c11a10e0043823420014860468404010c08d0825e671c006127504,0x8481005902120402f2d010900f89607b8424012c68109004902020033296049c080240101620094340802424cd02000a949280424012608480054a581ba1090,0x500848024810900bc9450]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 246 388 [0xa27a67e6cfc9e9a88b7184f04a13b31829d42db46acc2f3d4484f7960c519a36a73a10276dd42af10ce757809955eaa1aedba82ed4e70340315e22bddb63a5b,0x1e54456fdd26e8299b2938c24cd10e90dab69d2d7704c4199bc79bacf433d399bb76894b61b2d42c623404e1987b24d5b10d8879c0314fc9f9282628c9f9a4f1,0x25f60984a68f30da2ca65a5a8c982bc44d1666c57829da50dcd9bb6a36a73d999bb76b3ea82a3616d0e65bf334424421]) (by decide+kernel)
def stopd6_12:=stops 40 [0x670429904012c082060802501010979d8106f41004b23040402429918200f8960404011752c0808022da58d0202012164681007c4902120048a9604242da012c,0x24e157009204c4006c50c115098802481310044940400286c50c093b1004903e420014860411b14760411b00292c0939d004902000d739824e001ae930400362,0x5af0800ce40e8048431d001993b082dd003b00062c83b8e000c53a837400629d8104bc51d81000a45f43021c68a3b020038d149604001ae29240938006b8a590,0x3823600ee3800664ee]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 234 369 [0xd43a031d9da8b9c8199e720827655a0ee8a5988185c096e4cdbe679cbbb8cdce77f33ce40f390dd53a5b6dddde60cae2bba066323641c9b06530cf065f2b6577,0xad5018ec6a3ea03398b4d4ae411a500c40cde0066b01a5040cde20c062f06d43403043600cd634a01968065a8d48276d1289351f50199c5a6a51200cce063f20,0x668f6900c379c76d011959833d8f69a98f18274cc0677027436d03da52b920c57d4b4d067b033b974cd3a169ae1968065a8eca76d044ae4d550d067300c7e019,0x29d371]) (by decide+kernel)
def stopd6_13:=stops 40 [0xc5223c600ec4613800ee2573800e6382da00ee28f3800ce1c13800ea30b0800e60ed0800e6a87001d47044c01d41f270019c1f27001dc2b20241dcb621046ce6,0x3393a1270294980818218748de821876849c086242104bd114e60833e02420c1621004841820038b338c34e00399194e003b918ce00398e2d9803b879478c01d,0x46f920dd8cfbe1da8d208b908082957238d82020a547024e05c12108fa70248424e042ea98049c0885d301cfbe1cf1be1637440c12636412]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 182 388 [0x973d4b6a5a85085ae8cf18e969a0d06a968912d28406830ce22d2d102036638e833f81d067f085519c47a1086152272ef69a08b5c89d0db6d32e685049b5d39c,0xeeee82d148520d057d4a7111d5e5a0a9c7412d01a1c3b5041d177052112a701406d4a78c41ce5a28120]) (by decide+kernel)
def stopd6_14:=stops 40 [0xe65b5045ea35c8274114ec8375b08182364114e93a15620608d910305c0e97c53208ed7c20608e91bd05c0ed1bd7c08ed08083957238d82020e547073e05f125,0xced002f1d1a181e3b34127803a96f45f5bb1f4e1049721da70b31591132e43b5d16b50314b95b91f4314664bd20b0c52e56dc7d1453a4e849c41a29240938834,0x483283a09020ca128241941d5a31003a341878014940ed0005241734003c86680cd00745cd000]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 84 417 [0x4849c30d05418904a13aaa5a294590931d7545974ded76d6f9a6ea266aaf36808815e02613816d155a440a40a15d02815c10a]) (by decide+kernel)
def stopd6_15:=stops 40 [0xaf446c94986446c8c0a20b93c43220813e439d11721fe88b908f0418d90418204f9041ce5c860812eda020b93c451fc103c73000c894290483225094620ca0e8,0x2558bd242831cf99c48b92931c08d5a0082e4f108f1c08d51331c08d51c37608f11151c08f1a00881e23a1023c474e04789bba22e7306446f28ce6441726ce60,0x1fe4811f24af603e4908697ad09103c423c913a0835cb9a01de5b87787397622e48bb8448b9]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 118 418 [0xa513fa41386a0d1c67504c9910a1486f54a148a1a8eba22218c76a27441da8ed434111b510ad37f041a8680da06839b68e8280d2d2d40098aacc6145524aa8c,0x8075]) (by decide+kernel)
def stopd6_16:=stops 40 [0xada5228fe000ada4b0bc003a5818895a22e0801d2c0524ad147f45bd0041de7a820ef0e73e445c917222e4831cf9a04881e24af0639f21fe48b91172408f9,0xdc46d00790d2488684ed1e72488ed248af1d398911b98915b711b4019f70911b70915a28fe001048423fc003346dfc003b7c000813b7c0a495a22fe001d222fe,0x502418eb241a61d2809063a49063074ec2418e96808005ca420802209d3e31063a73120c66920cd0c74]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 120 419 [0x255a432250b49e5084191350d906338644a168f4a1083226a1b20cb632d40196dbaf04dd169dfda5a1b9b8ab486d44813289285264ca8524fe92852283265429,0x9b7cd030a099c031d6f98b0323672338cb50644a10c6756806]) (by decide+kernel)
def stopd6_17:=stops 40 [0x1a14a479c9020c9492041831d29a0481064a49061373a63120c74c624083252483603a5a120c74920d68e9484831d20800739d21de18ab0018204eb241831ceb,0x2a18c9115c418e99d8831d3883183a41189863a41077863a423c1000c84880820c74820018205290418524e92418684e91e72418e9241831ce9a04831d248106,0xcc483224a490619b3a46049063a40073a23a43fc0223a490e18632f3120c6598b862acc04315672218abc4186c4c9c46]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 146 421 [0xa8e3320c57a4a01869da6bc480315d9a895a89d4efd30602609a2d0132a0b4739c8cc05304dd66c185056d42a049ce65a4f42828ab328b99101522d4168e942d,0x8cf60196815024d332d00cb46b98aa2bd2220c57a6a5a618ec636cc42712818df3]) (by decide+kernel)
def stopd6_18:=stops 40 [0x11d2003220814a490644342948f3920c892924191063a53409064494924417274857924474921c30c64921c30c89092418e4ce9cc483193989063a73120c8909,0x80242383bca70c6225587fe20c749bb804474989864474e6001911bca93980220b94273057804484949800c89090ef0c88e918100882e52108f0019121220219,0x8a8e0401211c292538e31929c77a0e739c77a29f39c706b8a39477a14728e0d729e8020041211c083bce51d08100484702f47288a8200748e9c0]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 210 349 [0x6d30806c3088488830179c201afd5110910aa20e192d041c320180d9e470e1906cb0363858060345805e32860361806bf088e8e192d28a619a86086e850f90b4,0xbe61081110930c06cf036da301b0c5a00bde0401afc22120aa035b8b406d72065a0196c60d4069f16a060da5a0d364ad006cb00d66b417ac036981b1c0d760,0x1180c1e06e33a09084301b9c5006e308603718831d0d8375aa1b2d80373803103079da83529c01b8ce80dbe03d64017ec]) (by decide+kernel)
def stopd6_19:=stops 40 [0xb24342668659204342869ca8ef4638998ef4638e04542729498e040105a008005ca4211e381004147080823947021493947021293944cc70200828e1bb040121,0x25276920588e98c080102ca4820054676b404008165844741002094c20400b2520800e29da08010c9da00864af0cf0400e904b7e56849820169280421640e90c,0x2702001ae94d00ef0073877800e73ac45c9003ae8120041232425256d02400c24b089003a4956007692002831d29a04800a4a6712007492c4549204]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 111 395 [0x2d834981bec0df603ed0f06f316d837b81bbc037b8a8b600de606ef0513bd43476a2ba1416b2ea05700c7405ded421286210ec863a0e8ea5510e82b6260c365b,0x57406971b06df33ba339b8c421135]) (by decide+kernel)
def stopd6_20:=stops 40 [0x17b02524843401dad09002090b4240031d25684805e4a423c9003352120041292400204ed2429256a42429276822a5007418082007482f40039d29040035ce9,0xc74a68120088e94d024008243409000c7494900bc18e94d02402f2521fe4801d222e481004a6812040082c21fe481004a4915095a4811509db40900c09292,0x12c488e9c41ae56e2f456ae1822b68020ef0092820ef001ce94880825c13b440412279d2080100db4a410a486d9da5ee08019a5ee9010043445c9003a445c9]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 166 440 [0x335b263109ecd44ef6c8660df60ded0f46c2d9b239838794e6b6480e1635083604b3103cb74b327988f34070706e199283c1c0c0dfe30c370ae8b5ca9cc0a21d,0xd74b5205b2410908346a038383c0f0703038b8b438241c5c8f35b241c4c0e360d93f9bf4c1c5c0de64d9ad920e2606ef00e264f9a16c90741c3c5a1b1d01c2ca,0x1516382363106681887500e3ef4cd838f916]) (by decide+kernel)
def stopd6_21:=stops 40 [0x62530810c2c94821c51876867821874c6049880c5241086a61896023971876b4049880c58457c1101894c204986252087a461da3ba00a6147f400e71150088e9,0x460f10a78408e964da10246433c11636433c12636412e293a087ac81b20880c0db4a4404106d9da08c6c6164363022030b29208a8c61dad011018596111d0440,0xc867822f33e424c11799f219e0871ce90a70cf04748c2b60441190cf0580f168126097232d9a0498246429da022090b2680882e545936680882a2b8e08ad0cf0,0x360cf046]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 79 411 [0x89ffbf13a27410ae92bd45dff7f7f3741b55eaf2db76dd114ce416757efd0ae092b89d1115c417457400dfea8cf50a200c37]) (by decide+kernel)
def stopd6_22:=stops 40 [0x2905c8cb60414a4119048e65e824712f61020953e61020ad3e610246f3a670220d3a42cc83c204eb4808a94f868082f4824211e082f4cd84082f4e90cf04b8d9,0x4a521220f3a44e410409f21660883c2052924166102768ee822c477411720825771ba0b70569ba087b571bad810f69ba08e64b940082548232801100ad464105,0x972cbd0421a12a7e1210d39f3b5a020952098b404402b53108f0473a6682208ea7c8e4a4207c825c92741101870db4a42cc1100db4a4e6c2cc11d290905990]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 90 417 [0x56a2d96c15c4e8289fed4801c9c84b45039381c9c807233bbf837f9257a8bbf5dff7eafbfa2dab6901e07d4763115d27f05e8b415e31da8233ff7e2]) (by decide+kernel)
def stopd6_23:=stops 23 [0x9f3a30440f93a10440f90412a20a6e821050ad3741153ae375b022a73763023993e6302095208cc604402b519041ca417232d810729046411538c49f809734bd,0x18b09527c62c2b49f5d11f83b42549f0ed0ad27d73c7ea812a40dba8402b4db09516127c5842b4]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 15 317 [0x3fe89fa5dfaefcb6ada]) (by decide+kernel)
def stop_d_6:=((((stopd6_0++(stopd6_1++stopd6_2))++(stopd6_3++(stopd6_4++stopd6_5)))++((stopd6_6++(stopd6_7++stopd6_8))++(stopd6_9++(stopd6_10++stopd6_11))))++(((stopd6_12++(stopd6_13++stopd6_14))++(stopd6_15++(stopd6_16++stopd6_17)))++((stopd6_18++(stopd6_19++stopd6_20))++(stopd6_21++(stopd6_22++stopd6_23)))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA stopl6_0 (LA stopl6_1 stopl6_2)) (LA stopl6_3 (LA stopl6_4 stopl6_5))) (LA (LA stopl6_6 (LA stopl6_7 stopl6_8)) (LA stopl6_9 (LA stopl6_10 stopl6_11)))) (LA (LA (LA stopl6_12 (LA stopl6_13 stopl6_14)) (LA stopl6_15 (LA stopl6_16 stopl6_17))) (LA (LA stopl6_18 (LA stopl6_19 stopl6_20)) (LA stopl6_21 (LA stopl6_22 stopl6_23)))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:943=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 314 314 943 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=943) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x3b8e945172ba63f8588b196e2c60051dac858c01dc2c60041dc31a2325d8211918748200232749c1192ec2001193bb908c97252a3e804772bd60023c41c464b9,0xe2913b1ea52200398a7e2dca4400772ee8febb63e9c0010a77040010a292c0010b00eee410a40f9e452a5e90d902f486d764bd5d71f486ca54bd5d51fc7bc200,0x3900107d441078fcc9f8af5df1bfa722efa4400770035f8e]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 269 317 [0x6803db505462d7da28b7a20c1e78c145a8b52041d0441880d40ba25535e0a03410061b05501335e82aa86c10803108f2943a91af141ba82203413aaa17d27a0a,0xd27349d06048209aa8515e3aaa12718e89d06714c508a53814fd98204c6a3ab5e281544050410d81f72028d7a00c40098ad5535e080d8c17774efc1409d01403,0x106203fce81041a02351]) (by decide+kernel)
def stopd7_1:=stops 40 [0x1ea77048800f2581007e3d8272007f447400fc09101004f00080e13b8008fc77720020ea880028c424c3a2001093440018425400407a9dd100083c960011f8fe,0x2023b42020e13f420f8823b4202fc7ac4f85e9c8800ee0800384ee0803f1cc139003ba23a007604880802591003c3b820e88012609100064a82043c400950400,0x88080284b34722ef44400772f08de70384bf383e257bee457ba0e12f793a2f6206297afa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 529 322 [0x478228e2940a0e9940998b229ba25f4da74c8899c52953f73e8b018624a0282d7f3d4aa2a87041772168259f55106fcc6551434442ea63102b94e70de3101a22,0xdae8aa2f6218e886097f8250413f26c62128d4b620db39067394f2fcd493d10874754d3c073448355e22028bf1b6019ce0a074401849a57d7a0d50c31641d108,0xda4ac86a27318eb3da0ff8da140a14f446d1349d3b6537443c377f81252542c2c6204d96bb6ddca058c14c46c61ed20a0dae706a085349630a0e8220b13304a0,0x8960982c6a4386d22b22074d67b5d485149e0a6089f388225e65a0ffa3d00dfea9a174fda4edc4c4f4effc747d45521c122ba5d392443e84b4d45521ca22997f,0xd31d05e41968207451e5e8114dbea9a76d18c2ba029daa99bfa8ae9444cdc2d408bed886d0cbed4038bd1c91531bf525eada43b8d4551932fe315d08e4ba3b56,0x4022333181f104d03a9163106938883b7c]) (by decide+kernel)
def stopd7_2:=stops 40 [0x801e3b6200447692c802ff900207d801f32fc444017f10100209c8201f8fd1dc8b71d1011ea3bf16e1bf177103223e437e2ff9062ee2020c7cf23c5ef200a0ee,0x20200192908701f8eb041ea56af187a91e48e1ea4782001ea7685187a94e383d4a71c1ea57860f52ac307a95e10e1ea559238023c023d95e011e4af007bf1dbc,0x1c03f1ce0037e3ac0064793ae2000c8929001bf1dfc80063ae]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 431 347 [0xb59f76de5fa7493110b352dd440ea142221d4aa0a00c10756bc49c130737f0d40542019bf88838a68f537f34106fe511d0520290e8e21d050906a14218840574,0xd7a37a411cd35e6a1b93d0221af29d319ab86c4059ed808a1281ccd9c408db3c407c6277014e86eff4f149d10bbfb7a745bfd434042d24d047453b79fd210e0d,0xaa1ea22605b474480d66218e8680a1d041e0774820de30dea0a606981508d30daa50cb60e9630d00c4a183694430a0686e250c37034a5f3399882de4350805d1,0x47a0847475e8f790ee78b314d2e63a2392aa5b5133c438651bd5020282842e4b4405435153a8350932d014ed479a3dd4757519686a165105a2909907413d48]) (by decide+kernel)
def stopd7_3:=stops 40 [0x792c802bf9002075801f32bc444015fc805a3ba2020041290400384ed0403f1db109003b621204012de40028ce788080051a4a38023d9ce3b90039c744040125,0x1111f32df91d395f1096cbd0440384f91f10440e92030384ef2591857f22030eb1f318578888c2be2022031290430384ed05f861da1e240af0f1045680201c27,0x25d2bce098976104c401dc262a881f2b04c551ba26220e5cf221d2f49647ccbb111e440f3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 426 355 [0xcc0ae9b05ab3b168ee96cd82d7902d592115cc365128ef511d9e6ed0f7704081dcc14865d5505219a96c4dba217725b4080620f194e8862101ecc1da88420e94,0xba92c893a0b3da221035106a4b22382c35e8410697b292c95d74f5e854d414205206a0ded74467f05b302d5ddb6816bd9f2d4924016cc053327873ca05d14615,0x8e08683a85c82db90d448d83b6c016dc281745515c4341d7750d893d3bdf96808eea2040350d80b6617ff1e30410293a24b28533da6a10a9049d059ed35155e,0xa8688d476a0882aa1a8ece9db7cff503f6ba5beda8ea3cbd0259221544ea6fba0b6e05b314d26e494fa8df0a69116c36082db9d0a8c65a6b06339b1a140ea172,0x10a0b413de5544aa4105bb2016ed6a06a257fa13ba]) (by decide+kernel)
def stopd7_4:=stops 40 [0xc03b8a55517a1224364eac21b2747d41103e47d42003b8844615e3460861da42200af1a30400ed211105d8d180107710892e9762624061d64ba30af1310040eb,0xa91f47f3a91fc5246f0168b1dc3805a39c006b475b00168ed1011bc404015e3ad16e11e308f08f0047820bb20312904002ec825270005d9dc101000bb4b0005d,0x1590057841f700730fb8010770210718748210700749bd802bc2083803b841c0083]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 362 367 [0xd44f578cfb4d101301788d0140a0d28a40ce8448310f380a120b50811a908550401313a89e33c670440ea04c7505a881770d4e8a63350d35e20416a00c42196a,0x1d1027cf18844124b20a65a33c31c41b06a67f9c139d20d8833fed440195550a82820d99f8c27aa8c1d79b187949ec6234406d0224024550440249315aa3106e,0x94f43ee43718eb3da1e09461b3d20c46c65b00c375154371809ba23ea1b040188ae8ad11e8883710ce7437c40285fc41cf51a01fed411021e72018974c608822,0x2388b0420]) (by decide+kernel)
def stopd7_5:=stops 40 [0x38febca3f9888de0050419da0020cb1dc3800419ce0030419d610e0020ceb600020ced11b1bc46c015e1820cbb006820cee0f9184787c8023c564b17e2b298bf,0xe24788f84893eb0eac9f381d257840e914768488748a335608f87499eb03a4519a23e1d2578c78488a33560c788f99eb063c519a31e23e5785884196ebd23faf,0x23e00af580081deb01003b561c2fd6044c6f2c0800ee580041dcb03d48f581]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 326 372 [0x24d5b1820828d4234f9c10806d4244f9c1ff42539c47a1db4d3037e808843da8f6a085416d0ae86ca738908400f6815084313a6c61b3d2d1be8affba85fd4fdd,0x6fb630dc15bd02fa8aa1b6d436a1b6883632d36d0c716f8b9d02dfc431d2ffea05bf881bec62100ba804d2612084fb9103262189b4c608820a750853e78caa8c,0x238a87742d41b8c7fc830da1ff0447c756098a3525b8f015ff9ca391a88518ff8949e08df38ea4019ce8d8c361b510dfbfe8c315a281a96891ac19]) (by decide+kernel)
def stopd7_6:=stops 40 [0x1f27cc747f31d11f2fd605893e8fe3fac6c08dd580ac1bab02f48f4c3964f88fa627d626206fac0498dd582964fac1cd27c72c615e23e30af580861da0072caf,0x672cd04fac5ed27d63e23d61c27d604146eac0800ce581001bcb0008339600106f2c5eb27d66423d67427d60034672c284bac284fb61cb27d2047f5843e4fb61,0x160e27d60626d60627d60050]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 340 380 [0x79a2811241222deedbcdff1ea5bdd036d406d4143a81303c43050e96339eeebd7f1d8c551bf7fd2fe9ff27e84081ea2feaa3a28c315a28031d046a1068210c74,0xd1050a10794b6ca29a5742a092bd809fa021ba040d4437e8e7f3a42e774155102947e41a8908e3fe1a555101914c933da85086928aa8694500617e26da8196a1,0x12b9134371550d9e82750d012a40aa8368bf8aa86d2a9100cb44239e23ba099bea12a98c14d16f0b46a0a01b4a822e4f4a81b62548b695d0d96a73c61a0196c5,0x36018e8a4b6502b4a280505]) (by decide+kernel)
def stopd7_7:=stops 40 [0xab010c3356001cb33d608f8033d6002067ac0028cd5808019ab0005198eb070031d60e0067ac0018cb5800319eb021c0196b001e3356300066ac0400dd583897,0x3c3c42448f5f11bd7bc6f31f1cb27d624093e63e23e4fac31d27d618e88f9beb11fc9f5863e08dd5808294dd585f247ac0528dd5839630cf5823e30cf5828619,0x1c09127c20488a37420488033824400833824401a338a04892e502449f0910f52]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 289 399 [0x7e986c0310829374365a684309f697d3114920c42285bc98844e411d406d089c89465275113900cf4c36210c1b4b49fa6210c40396c14dd34c370a1e8471d28a,0x26b2287440981f52d11d29ed4140e6c3554740db6a1b50d41b0f8c7404d742d036905b510a3d103a6d4b4c45e4360810aa0a6834d17945361f53d3a86c1d2d2,0xb411860a55105b102601825403511bd4361b186c03152903440db52341789a2a5352deeabb40db5235]) (by decide+kernel)
def stopd7_8:=stops 40 [0xa9261c0042a49800610a92a0020f2a4b180010a92c0f10020eee80151dc53b2a3d4a0054731400a8ee0911430cd0412230cd0910028cd0412200cd09100a0ce,0x18af0870f12ac3c4f15a49517a3812a3d432a447c820ca8f9d00151dc7002a3b820054292c083802a4982000ca92a0810e015254118005496040f10077000a31,0x80065494f800a8ed0f10040ef00bea57af9802bc3c41003b43c428ca71c1e2538e0f12bc3c431561e2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 474 373 [0x880199c219f5106f540c0e35e204aa0a33e8199cb9ea2421030187414242af00663002ff87440198c2065f02fd813105748862102fbaa144276a20d4210c428c,0x32a8188c218ad00c42061f547445b42061b0065a23bf6783504b6a0825ba86c110caa06170061e925554aa06130e88128c67a0dc42060f16881200c42060b06,0x432041b6204404018fc0823a22a28063b02220cb45006031b90209a902a310818cc3a2a880496210d42c18bc0bde742d107bf10818ac4196d445b04206275474,0x7ba3af11b42dda8803154cff3d4428c4815406732019ac083667e30d83a00ce6a88518e832183680cdea8ada80cd604744836230ccf806033383602827110c06,0xc067700885032584a252019ad5422103238b4142ec3693a0da1ce874d10c4]) (by decide+kernel)
def stopd7_9:=stops 40 [0xee5ff1fd7f47f5fb1fd7e47f5f71fd20c117a082f551da14e0951da4802a3b402a20592e04015164b02d402a3b849402a3b990200a92c1c0802a494006548929,0x3b003497140068c24c2ee5001dc33a20bb00684184a8a761833d4a00183398a001833b801a0d53b801a2fb3b8a0b5f63d4a0b580398a17d96e2d7d8bd282d600,0x140060f62800c1cec8a003b8a00341aa9314ec00d24c5001549cc2ee5001cc50674b7ec00d1dc5]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 337 413 [0x8421089e5a235823b1d10225506c04d9e078a130d82099f11e914bd76a204240188447a6310aa3b189ffa8aa63ba08771006214a63a210a71895271849814b52,0x4a86026213b1809806276a12718e886338a6284529c0a1bf3501319c5544de453140aa2028845056e439c14089c34427350a11a850065a2236a0a10c424398e8,0xa8af0429031866576a2c0c409ba21884ce49a26846aa757d862a809d4671401883c244c9a46e20d4ec061a65740311060260e0ea10c45740131d1028813106d]) (by decide+kernel)
def stopd7_10:=stops 40 [0x45001cc5004c3b9014007714003667714001aa770ef94007714ec00ee2800c1cdb0a00398a0024b3b87140073140018ea2800f1d85001e3b8a300076146000ee,0xe50534b73811fcdfc7f29b8b72950bb282265d8d986a97a3bfd8bd2836660f529d8c1ea52b16fb0a763d4a4a307b143030e728006d4ee2152800ee280027ce6a,0x1268da93e42a4264f9409f1b535ca0b296d48a1099ae70a3f9c18f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 385 422 [0xd74e9ca4fd301164b2b982538626efb27992c0a53884550a6544b11ae92e1304579ff32853dc6228234a0c9c6245a8a988a08d2806215e5024c550a205796a14,0xa092c463b061a20408c7a88a218510af0420d3042bc4a58154a9a82819298abc404d50a4b50d6600982ef223c430a0a68980608aa4b1042606abc428a025108,0x143510b048242bc60651315505305754c401dd04d5e050d64c5d3a8501ddd7a1d358a407741677504f186732d100c369317469c55434a7a809886252c432a803,0x4602609450498226392d541040183505460d44025fa578803a3d2aa211a6351d5af]) (by decide+kernel)
def stopd7_11:=stops 40 [0xa79cc1965001cc5001259cc50006388a003c72140078e628c001c851800398a000d53d8a76007b14001aa7394ec00e72802c1ccc8a00398a1c497a50e1cbd,0xda51ec5035461ce53b0c39ca0024d398a001b5398854a00398a10980398a00089398a009873202800e62818600e628006cce62800354e61df2800e629d801cc5,0x50dfcb72950b32822659941b30d53d4a76987aa029d8f51df29d8f529d8354f52928354f629]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 409 450 [0x49d4f6284fd8a8c94416410854542e4d3960853a4a1ec4224a22fc2a84203452be32a84203444310a549dcdd10c67421d22acc839423553abe03108da880a082,0x4989c4808bd829a2a142c74222cf251109a55212ccd6615ccd0aaf80c04c42d00a0a29f20cb3d9ec44450793354a90450b2d0a64942a3dd382220bed150a997,0x20b8e1512fdd44210698c409d445e4288c78cf718e98831c3d26a7b0282a62052c1829884ca4289139a8222a54c42353145f33f98b1d0a130954cd5b27d82d52,0xe26281342dfc48a7531e4ea1407745357d434867531c428c34abcdfc8662245578e90cc50473652407741674978907671462353c910550d178910c344f2434c4,0x2a1c93898a40557efe2988ec]) (by decide+kernel)
def stopd7_12:=stops 40 [0x3b9800342b69600342b677300068c258c0d1e3b2b0034770019d2bdd0034770bb840077143892d4a1c396a509346d4d7215284266b943852dce0ca16e50e04b7,0x3a68ee1c00d064a4c3801a3093003418c25400d06bc94003419125000d0644950718034790cb800d1e43001a3c19296003478c2581c600d19d7001a33801a0c9,0x2fc6dcbf1b7c857b008fe1db50d1f64bf50d1f433a30af48500570035b8eea800d1d5e801a3bbd0034612e003]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 271 489 [0x3b1913320c8b9a0646cc4312ace3e63152218a466edb525660cf50da884e66da97f906239cc707c32007db020f7e45007d70880fae012aa82540950144bf4af1,0xa218e9a86b3431d2081f9c2c3c83f1906f3431d221820298792d0e666187737f9d45ea481988628c07df0ce41cd00603ef86711666188f38598bd4843ce31106,0x8ce351d8c61988622d07ef217f964d8e75103f5807df01bb7cc0312137719a1d00c939cacc1d10a2cc6210c07eb0ed445380603f58741f6684224830ce6861e6,0x2075ff07f710603f98dd7d47444d7483f795e21939a]) (by decide+kernel)
def stopd7_13:=stops 40 [0x6e725a3b5137215ec0a37f40168ee6031f49840083383ec9848f08f0020ce08f0020de08fc84784787d91e11fd09f08f0020ee08f13b27c6dc0083b86dc4ecbf,0x107f14be42bc0083ad3bb21d695e4c60201dc0028c45a498700116926001845a4a80083d692c600045a4b0404415c2020041dc17e02d1dd9035a3af20aeda3b4,0x28c40c8a4c3800819149800610322950010786452c2fd105717e80107774003227724380107714b80107714b80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 466 509 [0xa0fa2ba15b113a20a1430d29ec94534ae8560e57b013f4043748da886fea73fbf5518192706a2468a11c7fc34a9d480339d2173ba0a20c29baf2827ae9a0193f,0x11a5a19ff50b7523e30429a15d0a082bb99fe7a893b504044426b9c121113a14a6168806211d1b50131dd33dbc911d6bf7f1df3822146bb50a028d2745aa9a76,0x2e820b3522408aa2b8867da698632620405316264154174c7520124f9e3106e8213071304d3e720c125346a4089a77aa1091b93e9335e2a99fe70502738e8555,0x4d324d30d208102418ae19928371068817a80a0829859027868574281b8d3cae71200c32a45789aea100ce71250c2a57d790e7aea3410397f51d27051885137,0x1060991221a31b2240c74326414c416a59f1]) (by decide+kernel)
def stopd7_14:=stops 40 [0x3a003bba004893bba155803b87740073740018eae800f1d9d001e3bba300076746000ee09d001cc5560041dc55790afe80201cc75e0041dc75f90af0032700ee,0xec81a01d79057601da3739201da8a390af15d805e8dcc02f47840083b8e0010751c0020fa1710020ee17113b2fc2fc5c4bf171c857b038ffd093cbbe80261dc8,0x9945c4af48b0100ee1c0044049800611012a0020f404b180011012c0f30020ee0bf0100e]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 332 527 [0x416fe8e6b552ee815e200c742413518aea315f18573e508626424408a74080a8538c14c28ae22bc102718214d20cf508d8c6742344019ea0428c3506a0d8c177,0x93990d2f7e2a881a8cf510806a5a081090b1431b224fea844a9379b69d15dcae4c894e1ec7d086205e310862d7db51c9910266af5dea211b93f7265ff7266a09,0x31531d7a14f9c9e947e3093427b3693d4319348d1dc44f8c174ed469f394109e4c61428520c4688173653b906227ce0927325a61891a3bc6556fe09f388e2182,0x8315ecf51220c1a8845ab907757da6813c8]) (by decide+kernel)
def stopd7_15:=stops 40 [0x77079802b83cc0403b80402c770e0100e7001a01d600f403b58008076879802bcf402f58402f47840403b8e0080751c0100fa1710100ee48d1712fc7845c4bf,0xe1f70841d7483ec4eccf0fb48f2bc3ec884af60d1bc3ecec4af60b1fd8247f2ad805d808130ee400201dc380403980068075003d00ec007a01dcc00403b18008,0xc8720833c6e720860f4b06e440ae9db90884af321102ba6ea488815d3f0c84413]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 343 540 [0x8140d0aebcf3a040d467a8840352d05d794ee418a9f38b9fa1989106a812285b69d15dcae9ca29c0be8062bd09a21895f6d474a401305ebb9b193f7fdd29a825,0xa3b8298540c7704c1353b593a8515a69becf4a084e98067b0a849e0e99e9a218869679c14ceed4a10c1d7a04f9c430532d50c48d1dc4306d449f388e41885d42,0x239921a0237e088363059c6ea473243441114e09d13701a8aa2578881491c44857154b67e8120b6a2a8af20ce730ce7071315e69b26096a26e9ea6514c27ea61,0x3753515c46a1b8a44e900673c60aa8ae210c127a84e375]) (by decide+kernel)
def stopd7_16:=stops 40 [0x9dd482fc0084392540083b9005f80108705f8010612e61310573088be17e7624f801cf107500493107764dc57bac857c2c820eb321c8205750d491c8205752c,0x400184254100083c960460004259084ec41f6804ec0084380084993b985c6f4971bd25c415c1260041d4c2a2f9108c2bc011095e17e1001dc17f0841f600411,0x301078ed840041f7e8417f7041e376e0827c5f40083b800890773a0020ee00f041dc107001093]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 299 558 [0x3a04498311ce09a0130cd7d442109027a020f54a3d1d04738903fe0947d1205711215c42128c44eaa1a4e09038b36aa7176304dea3753ceae07877f1883707bf,0xb5f68279a51e6af5dea204dc14ea1410a8c9861aaa19cc35e144619cea310a8482ea2b63ea30ce608120c77a86b3b443ba30ce74243b828c4068a310815eaaa6,0x8100c571086229ebbf177437f3737fa86e37b239f21a20111bd91cf90d10630da89544204818]) (by decide+kernel)
def stopd7_17:=stops 40 [0x20c258c041e3b2100107d420020ebf40041de00acc41dd480082c87200020b21c004182c9705a801077158801077204c00421c0041579dd700083c86dc0020cf,0xe4b038c00833838c0083c87001064a775c0020ceb80041dd700083c870010192771918010773000207e52c600040ada580040fc9dc0040ad9dcc000898963000,0x610892800184224a838c0083c86001078c952cb80041e432e0010792c0020f064a586460041e4b00083d312c400041e4b00083c612cd80041]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 404 561 [0x84dc130592c5710bbda9d8c46ead11f513aeecff4dd2042128c7439c43e822883ff19af40f64a04f4041ec9481024210a3110c4d457043742188100c574221ba,0xa88103261a1546189dc430b185a8ee018ea46e0188484250c2d4d7d442421186141d2a84250c2d4d78b173e40321377499a14cf73e43da3cd162a405cd9428c4,0xc0472e52f9389a775513861630a0498ee4186d44aa20288551486140a3b9061b18864d00a1c694845c691544150e2c8b040471645769100cc4ddd466840437aa,0x10e6ca2a7724a09a0a246e05016876655a9021cc9c4d2110e64880d310589a45b972be480611cc5b9a141b93]) (by decide+kernel)
def stopd7_18:=stops 40 [0xc80005188498700113126403800849870010192930df8e0021261c0041849b60e002126001844c4a90000c212a00184184ab6000c212a001845e4a000611792a,0xee2530020ee002371dc004a441dc00415b9dc1b20041dc1b2004184ba1001075420020c255e80083bbd0010612e0020ad4ee005fe20ee0093620ee0014622624,0x8aa60bf842171f6da1083ec6561083ec3661083ee1082c7dc24c20fb852841f50840c3acaec0083b8024f95c01274ae2b90020]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 313 577 [0xac04938091f0e886048d813a22fc830248c048f874030246c0ea11a221ba10810823d928106e018122e06700cb51a233e2029e29091302680a2267c411e19a88,0x6bc371049f9d009373bd410917049d85848f874c1de1d1ecff4dd0b389af4824dc3b82050a5ce80246c8776409331062ba4210215444684200c092f2a8843024,0x53f7e2a884018ea46e2a684818e849785864477645fe5210240d4094708973a20ce70093f207411dd54a709230848b809433a326efa982c9e653d49769b9a99d,0x4a5913f108449dc253c824fc1296771219a42ef29c75d0dea]) (by decide+kernel)
def stopd7_19:=stops 40 [0xb843801424c11d0050930400294248101005092040401424cc3e3fb0e8ff4928c9f61b1fc46e5c6fb611b8df6191fcaf5713ed8af49f4a11fd15cc17e60620bb,0x6a11202009e04245e842408fd01f0bf681001ee10917ee831761035e3e4206447c9c0c5d840c28f9080831f270f17a10334bd38c0bd09e0bd0826a08f50826a5,0x1181e3b42622f4100f87e87b82007eb4080802]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 327 593 [0xa04ce06822bf18a9c10ee257c412ae46188404a99dea0d4d7806080c620b529f901482e7bfe5a850fac9ce2b1fce3eb3cf9fe30bf15e0f914719f84a780b51d1,0x3eb23b6cb7daa5e5b4e8062070d820e0859cc3050329ead1a95519bfa30c14c19682083519c5504102116a06315a20812103804ab8774081e30254c3ba0b6a53,0xd33689f19a96c21eda76db7be334f48bf1db76dbc256c210e8bfa7dbb40329eadbe3212c6412be07154b694bcb629d1551f1948256c0e6c4b4cab7ab6a5ba789,0x1035105a350d92c15442050a]) (by decide+kernel)
def stopd7_20:=stops 40 [0x38c01e436e0400790d0819a00ed080111da1038c019f7020033ce300076b029b0076840178ed09e001dac823000963078568460f0ed29b0057b07400ed60f0af,0x2de7584001af2521000644949c0018eb080030a4a42020019297818af002de57843ba00758408774012b641021c02547001e3b590400792c7878ad08f0f1da10,0x83810049420e040127641070049873c29c20e7873ba0018eb64100064a9e062ac23c0c75800c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 527 374 [0xc4b9c1624fa8819e923f5e084b9825bd688dc8904b58259dce4b344a8ec9bb691a939d210c960da8492b939d46085b52ff0d88519695406ea1a618350ddb46a4,0xd0100c45b4ca483154b620db3906240688633c4ad9863b82100c552da65350436ce0188b7ce0aa042985196a5af8cb6a5fe1b0441812e64b2543025bd6a8c18,0xad0408104bf825ec946205519e04b980d423a645131368062a8268e8062352dcd09b96827441b183188e71540857020ce36d41a8825ddce21880d10b9c258812,0x7388692f2804098f04c58c32d1a8825808f3892f36c62098910d1081114e5b50263d6804c38430262c8040260cad0aa0b48329d54097f5a0130e30c097b004c1,0xa2519af09b304d784584d5838a422fd514b5398809a7084d1901a7148220a11775fce7148ce095e620522d378c18c099f004cdada8294b099b024218132e0993,0x8cf09bb23628443104d79d133ea24784db90c3d46786c1d56e30440135676]) (by decide+kernel)
def stopd7_21:=stops 40 [0x8ed0401e1dac803c3b832de15e2e601e19e11a008f08d00f0cf00612579c00f0ef0801e0a4b420200f12d082e600cf08d0800cf1c7001ce39d0039c20e002925,0x2c97040028b258101002c96040400b25c1049401dc10009e9cc1024c01dcc8e003b993a00773208005258c82020096040021677200898021c11d26009700782,0xd020039c21200778415100730401a8b21c10264016438e002c77043800b25c1000449643900400590e7400b1dc11d0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 439 620 [0x967fa9d0d0270c5a0cf4eda81444526833d3b69a138eb604df81c74a3154b7ce8104e189e04df803154b7ce04f11d1b2b6628c7412861ba891e916bc03115d8c,0x4f5314628c2198682420cf06a0a7c98139ea8139604683b8806126c9886770c278aa1a6e984b3a826a0e7009cb0cfcbcccc3113084c113cc1a86a67e4030d1df,0x7b441ff8c09d702e32d015144c67a0bd432f22013a658e227a4196a4227ab5e16806083a218a30274c02018ef183521a9154d7a632c138673821ed99fc452200,0xdec9680623dd7c66bd04f7ade73da88109ef00604f59ed95afb6a5fe29f89ff30c437b2218ef50409e73db2213c6478dec88b4277c99f68e3a9525ed91613b67,0x54109db02c961b429d77b6db3eda76a247d4368e4b3edb38867a0973a120604f98b50c5122163abdb47b640275c0a67b57acf042]) (by decide+kernel)
def stopd7_22:=stops 40 [0x70057849c00e7040241da10100909684b820076c60808025a0807c3b43dc1003b5a0404012508080069a58112020096042400ed08481004b420200292901f0af,0x990120cf0044a578588400739c0120ef1d100578fd802bd03a0076800c52bc55c00a3b499c00a3b424e002925080088c52581048400a4b02620076ba0028ed15,0x24e007b040403e278d0202009a0404002a53c080800a4e0200f87f340800f61c10057881802bc4bc6f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 426 621 [0x8142610a030507a1c282c8fa86c27ec139e09c76a65a99f6c53a80a070501861c27fc8fa86c27eccfb76c6257b604fb9da8946153f92adb62388b7f24772d9b,0x392b60143e00c28fec8140eb623a12d2d9b11c17512b66cb5d770a035ba82018213c6058cf0da1b5d7709ff5b40cb50d6c850d90b0285d1881365aedb7709fb0,0xd4401912481a0810519848196a0620dd4e31085186dfe2186d4bfc4084fb80315a06d443df2815a145e027bba6fe63028ac20b4289c0851191d050f8d83b884f,0xc970cb632d027cc0a0622bf154a27a1f4b4832d42d786c2d2ff09ef54e700c404f5848dc86f5f6a862a882249370421461b7f80827428dc06e01883443027dce,0x28c4147601ea051fa12961a4bf57a8914f102a8ad817e0eaf57102a882d8051d8161a55ea2129e84215b084a4c3028ac907a018144e21]) (by decide+kernel)
def stopd7_23:=stops 40 [0x29b007704f000ee08c004c4b023000106960460e802581180200960460f0ee08c0f1d8104bcbe082525f04113007f07c84006f0411b2f8375d003f024e002934,0x40cd0077046002425812e118004b023001012c38c001d810e3000960460007e52c08c0a6c02581005e3b027800760461e002581183c3b0e30007704003f27704,0x819a00f258100223b0e003c77200800f2581001e0a94b03742003c9604007852581038c019d7020033ae0400770438f00770]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 480 654 [0x10061bb623c431d02c798523ad18c900cbfcd8fa491e4b0621428ce78214673839dfabc9c1026a08ca630d00cb63ce30b205fc646d201868821460521815e141,0xe711e093b482ea22ff0b505b0dbc52874e40295d512bfc2da8839c47ab6205014a601b4293dce8f113f20c5686de2943a72257fd40a4b168ee093f4883244934,0x65fe13c74e4b429cc5fe14c643a72257fd40a6f54b79d0b96352d05d251ce85a0a6b2bc414ce0a635a14be0a5b7392c8ce4d10a4f46d26ed89030291d68062,0x5029fd52d00c4b9c031218c4829edcf19c330413c6d414eee71d39e19968523aa70cc474e4965a3380620e711e09ce5fe093b482d5e0da14d69125e293620a67,0x9cf18150e10c40ce8b7514790533db0d96d4421506550d8338151e8c4aa20b73f27691a98b30a8b33833922c2a1c15063616dbf940ce730c40ce025b2ff50c37,0x1890152e3505498101ba84f1cb92d8061b04030291c0545813385a21]) (by decide+kernel)
def stopd7_24:=stops 40 [0xa0dd0810e012a0810ee802541001e909604b8400792c0800f404b0e003c76043800f25811e1e3b02071803c865c0800f219702003c960438f00792c0819a00ec,0x400185254101000c94040400325411e063b800b795c1000b79dc102bc01cc1021c0484a825c2043804a82043809895200810e012a0810e002a52a0810e0020d2,0xc95047400325411e063a800616f3a82000c2de95040af001922080035e4a02000d792a08003224a02000c892a08003404a8e000c7504380032541000614940,0x37420]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 466 678 [0x782468ee3cb244c8263397cea113223cb24b04cf6f3a2581a25b00c37ce6c1a426a7bccace0daca0b6841334c7624da06738862a96d08a099eff04a3044a1b0d,0xce5f60188e710c4863105e700c5ce81850e743ce84841aa3c920c40a0a026979c58244098236a3a23c4e70aea2919c734b5fd9a8b9c4306a22f3886113221882,0x539a99685268b517d86ea08837196850b184f2d2aa7ed932ff00c2d42daa9abfea0a4019682f64188986b303489a447564d89a440939b489a6a1404966ba4b28,0x29612018584a24c34a225a54e5a4b19fdaa7298151685d4cae9d440e9c65a14e4e304becb4b89945300c2850a050a4d5a218504a040a5a46d233d4a7112c1084,0x98c91d190530a036ba8f040aadafa4a2648aa59cdf68962c670f7cea589a093e72698a9ca71969447ce4da7]) (by decide+kernel)
def stopd7_25:=stops 40 [0x64a4c37e1070049820e002924083800a49820e040124083810049873c29820e787304001a425412e100064a82000d312a40100064a82000c1529504001820d2a,0x7887040061277041c02424c12e1070049820e0101261c7001cc1071c0093041c02624c8020e0093041c002a52608380041a4c1ba1070049820e740126083800,0x7003c3b821c00f12e00f02a4ee0801e054a5c1ba01e1dc1003c1496040401e25819611e1dc105cc019c105cc03c4382006213b82342003382342003b823420]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 542 729 [0x415050415d0a1b116c0a17d855ec9464d45e72a04140ae8218c281415fed7be7a86824a9f38062a83185054eda8b9c8339d0338860a196ad01a890a0a02179ed,0xcc7751b2f3a2509024ea142f983a23c29a05a8815e26edc93222d85113bc8e82a86c253742932b9a15e1513a889886c62bc280613ca7415d36514dd3259b3ca7,0x188399f3c62a822281ccdda86fcc61dcc447c157a2f391f37a42ba50dc9402e3e29b26086cde6e8256c5ce81850219f385a2e42d3359d44af2808af56c40979,0xe6913c136709e7043ce4e13514e1258f246f1902859ffb087244030a08a14b7344d4489f188f1f49a279cbaa45ce26cc17e61b33041049a24d405b4123e6ce92,0x8906a2dd447959ca57da6d8338e738db97e41bc9a8af310c3436b9c40b33ad98219305539668d0449fa6a2dcebe61464d02069867382158eff85b5516e6db339,0x2127e93d14e6089d494c46b3b3fd9fa53a1a854c4b415671]) (by decide+kernel)
def stopd7_26:=stops 40 [0xe421c11d0014f4b82311803b832c20090870658474012e4001e1dc01e0a3b010078760b9807867046807867046807877003092b803c907704b807877007900ee,0xc4b03dc20200963408080248109003b021204012c08080484b900404012c08080054a581ba101004b02020029288c1001dc1007c3b9a040073042400ee080053,0x26200292c080054c4b02001410696047400525834a1001dc1055c01dc127003982620077040402425812e101004b230404012c080807]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 574 544 [0x9ce17568c468202e9c8d64e42e8c4196c30cc0173e186911aa9c83502e6d1894fc3402e5c16b6047a22d8080605c982d5c219c2e3c216184644395227d446ae7,0xb3680c4b3b892c0311c082176e1b615bea70292c6d9e2cb28505db8310c08187e0c3b0186e116c2b6c1b0473c6218690e710c145be710c4738064fc4302ecc01,0x26c2430fc0ee2b6d9b0c5702ccf917698c45b365aebb861d847863a15b0bbf061b8da0314d4e2bfc313c819ce853a441416c0bbb26c24b482241689626c253bd,0x830bc15ce0db3c59650a0bc706358bfc319c06318317c018b6030dc22d85718369d4da28f5044b4322c312c5aee0ff806213c956a2da14e9423c0c47256c0bc3,0xe586c24318c191611633c48b6d9b0c8702c285c2ed3188b66cb5d770c5f20320cee233e3031fc082178e1b615d6a70316c6c278b2c818f60317c18ee0c730637,0x2f3c068577917f83b82275206499a190320c22e3350322c19467715427c6064f90a5cd40c9b03b86459dc325c1926044f2506478da2da14e90323c063f92b605,0xb4a3c8312be312f40cb3169a219ce8fa8871c832ff4afb40d75a4484798e22bfc32cc0629a9cd88d0caf065582f3ce815e6a740547aff00c48313c0653855120,0x198e1544282f4c1b146057ba30d0330c0189e45fe218ce23c42169a80cbf00ba065d832dce]) (by decide+kernel)
def stopd7_27:=stops 40 [0xba00973a0100ee38e801dc8023a009606eba00761d9840077040018a7704002a425812e1000a4b069420014960415700292c2670800525812700149204c400ec,0xdc57e10019c1f210019c1f21001dc1056401dc1046cae0823600ee0800664ee0841600ee0dd3800ee0860a57040060a773a0120ee08e80484b825dd003b82055,0x802055804382540077203800ee08004a4ee080129cee0015300ee38002a4ee08002a6625894a1001dc1044c01dc0020e41dc7000419]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 661 702 [0xa88fa8871c14af40aff0335c5a6819d640b11e06738338c9d0b4d1084798e5fe22234337c19b60bd33a8a066b80c5353dfe1986a819a6551086678332c1a52ff,0xd50500da19fe437d27a19e6416d085ed920b5f5a573751bbfc15e0ab79c0cfb067b9080cf320da57db18842219e22759363110848062a8206778740331c430d,0x664341c01819f690252beda97f8a7e27fe31028f52bc2d3d5193f10c4afb6a4eb223c17aee688f20b98c45ff510067b84017bea86daee5fe068392bc10b79c34,0x2bb9c410da496821f440351067f8bfed8564367d98c759ed0d0f02c8564479686c367d98c759edf431cbfcd15b10c0be3005b1804bfc10d0b0090bc88da82ad6,0x1b21cd8c759eda82806d438d220cbb2e7f4345c876d5999b101a2671a40cb722d86d08f4ad144b0102f9c80b675a14cdd0d8b339d679dd1141a1e6b240d03006,0x64f720248f2210d421a460d1f3b68689bd00cf6a0a01b4348c86824f432fc81b6217d6482dad693cdd0dabcc430631ff10d1f341208df381a363d154b6a48f22,0x970c7757da68f6c88faaa817e6a8352d4a4f900d2708359ea33d4c70570533f38ae1a4e1ed940ef7fa1753c8219e20d02fbca4f977b43442d0c8c812200d1b08,0x4339c034ac876e4034bc08bfc2d00d2b02154b63042fdc4b3165fe21be700c6704088464f]) (by decide+kernel)
def stopd7_28:=stops 40 [0x20ee08700484b825ce003b82002c13b87942003b820008990870e8802b820e8803b8c9c015c7004c3b82254803b820fe803b82129803b820fd803b900401210e,0x67c01cc102640484382002253b82c420039804090770f0840077040f300771c00582770f29c00771c0060e771c0076a771489c00771c1e300771c002de771c01,0x202143129f830af681061ce10cac01d810ca401d811894ae0838200ee0820600ee0825e57040025e77040123521c10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 422 833 [0x9b87fd05a6fb2dc821a4a4b4049b2445a0973a25a86239c0311eabc032d8c56dfb2219e888319ea21133f3880d33461b0b6a2409ce1b8c422b79d5e8b6f39ed4,0xb26448347528cb266da884781a9657fc8863acf688353c51b20181a96550351c8350c22610f30db434fc5692243220d034ec02a3e3fced7443a32dc8a2c29106,0x59ef79e710c47382492206b18111f0420e6040c81a14937bcf3885181abe034dd6d41665325a1ae86a7847d554859d4b4659c106ad8501aae74349d69a1aa604,0x6a3266f317d9806b7aef9045a018208065df3033cd99272898928e4a9e5084311cf181ad600d6b12c672bf50359c5a905fb3510aa5a1ace045795f10c12c2910,0x15035cc683529ea08284032db6419683529ed8067a219e8867b5034dc8678daafd9a885549b24359da7a1e88886]) (by decide+kernel)
def stopd7_29:=stops 40 [0x33c894615e1621061ce706483bc744615e3f630af40e861da1270a1892849c30e7043241da1010c909684b821876c60808625a0be0c3b43dc10c3b5a04043125,0xc52fc25c12637630404991d68101264d420af823f5a044c7b9c1cd2ec24e942934093a51ecd0202949a0405285270d024a3d8704615e20630af6271bc264648,0x125385d8539c2bc29dd15e14e1051da14e1011da1024c11f2206989f46717d03a4c6ea6]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 292 861 [0x40286d420b4b60186e218499b529c40af24eda94e55f204f416cfe090141b6a3b951e33f87bba053fbb68842a822077b608f05809a8d83bdb457c032d06a53db,0x7909f814569453b838bf2495fddc6f82fe3bc110bfe57f12fe3bc42a9bfaa82a9cd7809825f8268a701056d38e8257a70a088a71d040e8026aa3a0831d54b6a2,0x1df9d9282d04018ce351186096c402418ae6b102f0452720d43b645740098290a629db79c45ff1]) (by decide+kernel)
def stopd7_30:=stops 40 [0x5ee82f4af0817a28ed08082f4ed082a208f50b10858d740e8b1ba18a58bf8c1011647417c2c7e87b822c7eb40808b26a112022c9e0411d047efc2c5fb40858f7,0xa424e04788de8fff1717e83e17bf2417ff3815efbe15efbe17e1bbf0bd681171eed9a043dda04907bb4081567bb409c0e76811f1ced020549ea0ac48374e05e9,0xf810549da1010cc9fa76e1011da1baf811da1010ae094be0428e908f810a4]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 305 630 [0x10b5006338244198f2d1423a080310820b4a9db4b51588df2a4ae2f9a89dc1c5e1b166f957f0d8b3bc3135100e22fe2df288bfd3e5e10bcb7cb6b7e169a89be5,0x906d116fc39350404e7a40196db406c795e6c032d11ea0a20c94ee099492df6d4520cba2b443c5cf0f6f862597f8c76a53db117e1b769c0311d1048aeda81b06,0xdb181b3e36a5388841394e0a31c4829c09c0d9b3b680821b3e0d9b2bc0731cd2bf406bf835cc18a60a3b1520d973a1b26158803bb52aa29fc18c44fe958ad241,0x15113d4376821074759264290315c37c6d8825ead40828e1e5f]) (by decide+kernel)
def stopd7_31:=stops 40 [0x1da10106d9fa102cc11da1010409ea93e17a1073e04938e8822f4c9c117a802025c8ea06c10123a089a4bd1fb045ea07c08ed0808294fc080889cfc0858608f5,0x916cfd3b90808ed0f70520fd0f705c0ed0f77c08ed0f7f85eb40809726ad9a04049ab4080a426ad02055824d5a0405c1256811f02495a04f87aa40520fd7c901,0x17c907e82f9c0ed7c0be1daf817c3f6304f87e84048ba7e87b825c7e87b826293b43dcee411da1ee08204f5080]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 336 872 [0xd09fd5a8f8a3a4af74d1b1d0b5081a8515a28bf408cfe1e0988bf11c1f1f3f878a6ad46b04765fdb51dc47a82958f36d4404e1ec049426d103bd4120cb5461a2,0x78e3ed170700f16fcacc17f457c0d57a94f6c102fd06c15e9e5e65f8aed01d2fedf045f6c436865f6a01c5f97c87248dfa92f2dd442409ba872c97f18ae8cbe5,0x1f31583a3cab32335fd00e2c78ad772f974429fddf2f942ecbfb6d5620e8f28ce5f249cc6f8bb7192f2d07407117f01c16026a360ef6c47421e5fdb97cba1680,0x29bbe1b35053864fe0ef6d0557e49b0532fc47a884215a0a849b6de5fd4425cc267f2c7b2ef]) (by decide+kernel)
def stopd7_32:=stops 40 [0xb186f411fa106f411fb18202908ec608156091d8c101704b633e0476c608f8125a1010729f9182020e54f02021893f2304043129e044ab047a82f8b8fd8df0bd,0xa425a12ef811da1073e0492847c089ad2908089acf90421320dd0808426423a092bcbd08092bcfd62b045ec60809723b19b04048e824ad2f63024ad3f46f4117,0x25db0237440c1172098bcbd2c50808ed0820608f90970ab046eb1684047e82e120ed080b8484b425c1703b5f029076847c0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 379 647 [0x1eeea309c1dc370c8e078bc36bc6dde5e1b7e0dbb008b84da2077a828eb84c4f2897825fc1c6fa47c7c4f2ef1868a7f11c46d89e41035158ee1b1653f9492e41,0xf8786dd95a8d608ecbfb6a3baff503ea08bcd2bf886bb8b513b82b0dc706e191d7790c9709dc1d1d5990db337ddc324cbfbb8a168f8f93257f77770dc7038cfe,0x777117a43181b960b4118f44bd06db91b4eabea251f8c40192f2d23e0196d41052279ac031dc047720c6fa0421540dab05a8bf408cfe1e1b7e04b4bf11c1f1f3,0x64d9550475882158f104bd5a3511ac0dd70b0dd306e58bf1ba92d0327c3b5106eda30375c2b44422243144897f4ecc80a0b67f140a00dd303688240815a1b9e2,0x100ddf253f888377ca324c935f7e2aeb586c3835ec145600cb5200cb]) (by decide+kernel)
def stopd7_33:=stops 40 [0x39c23e9c73849ce8f509385d4f6093885cf60827208f9045925e84045927ea58822f48a42023d47242023f42163823b4223597a53208bd0432f20dd0853208fd,0xb824a11f4e1492849c2ea2934093885c52681270ab9ea1050a29ba1074c51ba108ac51daf850419da57e1051ba1f21051ba7761051daf9d0a3b5f0ab95e12770,0x46352f450cbc8374b1420a3b425c2ac51ba1073e1492be157147684148be6eb1984146eb18841476933be1476849c2]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 316 808 [0xc62421063c141bfd91220c621a895c451822770deb10e0f8fb2243d3ba8c45b5106f384200cb411864fe4ec837d08406f39dd06ed8378d3f86e79f990b225be5,0x1eda8806de13c6065f916f0b44c78c4edbc44f664db50d27401b3e775f529c6a1397f50366d6aa74ea070d032cd664ba0a0d975a1bde1da821b2607444412f56,0xd44036f31e313b6f270476afb4030367ced4a71a84e0a9d6bc0366d697e2037ccb5e1b2eb55e0181b26b7883819ae35d2c798c272516f0b4543051a818810273,0x31e2f416f0120c0df70261821bee10c1409862bc44eafb4278c0ceb22de168]) (by decide+kernel)
def stopd7_34:=stops 40 [0x473a59be7476932ba2bd03a906ea00ab746ea075c0ed40f9d1dae8664bd20b745eb1b8fa7661564f862c82fc2ac314bf7c18a579c0c52ec374314bd0858e28ed,0xfceece15e2b320bf0ab1592fdf0ac95e2b21525eb1d8def882caf383325f9db9c2bc2c5d16ec723fa074b8dd40d9d1bb51d17a80314bd2c77457962ba2bc73e7,0x57e709f0f9e04787cbe23c3e4e13e1f21564f87c9c2]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 328 894 [0x9a76c2ccdf41c154468af40319d2bc45b493cda44c7b441bf0b3495e6d350433695fc27eaf10c376a11c410d8b369042190f33410b7da9b661666ba5dfc4c32d,0x9da68535e1bfd41c70499ea200c671a8ac30debea29f97f515a0184ecf5116888198df15e2eeaf15a36c030dc477578ad15b2f48a6df839a76d1a82e9384849,0xdee682d097a47437c7d9bff394cfc01c5fe30bfa86c2d074a49efe693888617e2385b354883b7e0663a82d0979b52d067341267a8836a1be3886d43710342ba0,0x1682346a1b2718c56aa82ebcccdf44c313fe4ff1c5fc5ffa88f8ea]) (by decide+kernel)
def stopd7_35:=stops 40 [0x7c0af1fb7c5784a8b8df6c12a1befaa15ec863f876842dea1c2ed9047f63f1fc2052ae379b040a5379f08995e7044cbb1cf820ce763d7c5788984197a57fc08f,0xd9ce120ef1cf8e1cef8e1359d6709acbb7c7241de3ca1564fb268fec963f8e8f02bdf0e895e64eb89f4691fd9247f30b085b934ae27db13493ec8e3fb228fe3f,0x1c3292f4704e17658a70af3896a5]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 329 897 [0x1c6f9ab54617f196abc471215b5118f57d4319f38c6231eaf33988af0bf123d5083683bd4400e218ae2719f7eee8102731cbf35e4185f89a23587099d2bb9a22,0xaa0785f83ff185f85aa7e8aa2d045a264f3682402c7bf5786e220e78b1efd5e1b88a38bd54d1a6a210841682c96404385c0707ad1b669d5df81c2e76a73c421,0xd6d20d33cf64179683a2154dfd1cf4ad5505e0d44774dd497d4b4a7a9694e2f39e5a02aa5aaa5a08905b510318aa17ced0416a0ce25545768d734ea108bf0e74,0x150386d68204e]) (by decide+kernel)
def stopd7_36:=stops 40 [0x532f4e32897a77a5824f9869c2dc7952dc9f64f385ba329c2fd18ce16e60e76a5e8f19de97e3ca3c65f9488f197a8c270bf257385b9c2c92fcb1ce15e70cacbd,0xaf6591bdf08195ecae11f19ecaa11f19e1067e41ae133c2419ef8266419e44bc0af7c44a57a5cae27c2c422e35c2c424835c2c427039c2c423e39c73e80739c6,0x3610327c25cefc9f29d17c2ac40c9f32be0568e0f02bc40f815ef8704]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 257 848 [0x1541a9af0670550386d682100e231bf85a1abe41c467505a0a331c4356c1686ab9463a1c3edfdd57bf8bbae8b73c8070f829aea37f1285a5473c4efc2d041682,0xdd75a28d154140e806e98142b4c0644406e5ad428c67a890d4bca419c46c0305d0d6b0276a0a44e0ff98eaa5a20631022eb98c45a06b3874416886200c56bb5,0x80377c0a0440397e22b9942c110620df75a21bb677f4c339c437882cf84ccfd02]) (by decide+kernel)
def stopd7_37:=stops 40 [0x6686000eed00051f1a000a3a740014a128d02fa00ee24f00a0ee26d04014259a093cbbd04da00ee65f1fd9747f08cb65e843295c6e842092f52ee413e53b209f,0x45ea5f822e59847fd061e28f9d12851f1a050c3a7400987720d000eed00051d1a000a3ab4004bd3bb4187803b87680073680018ead000f1d9a001e3bb430007,0x3c0050773004014258c0f283b120200a12c1350400ed480141dc26a00af663]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 318 888 [0x229d08653b061a2a8812a88389c0266d3510266d3197bc8857887139540e2702bde442a82954155100dbc40c6235881a81c3615a20aa211ed1a8ff9441bd5a0a,0xc838bc1c8e8c420e4314e2a95417bc81c4e0401821c868c11236a81071f8aa2dd540e2f540e3b20e37090715810838ac01c6610aa20e2f090715823420e2b086,0xb0e2b5440d4cda554486a247206d021463a24018924a10d8df5504505f8a33c91575ad02bde50a10c0e4306828a71094e082a8b1c10842181c7e1a96e8a70390,0x7861]) (by decide+kernel)
def stopd7_38:=stops 40 [0x50003225094000c8942540030a50940200194250080065095071803ca10cb800f284303340283b002250760718050675c00a0ce017941d9e00283b187800a12c,0xc40141d91810050961200a0ec24080284b04d4100509620040142580800a50941200a0ee13500a0ee1c014064a4c3800a50920e04014248381005093000d7942,0xa3f82f7c5a2f599c7f041caa0fc665045e820a5507e261822f44d4517226a0861da26a30af00982575400a0ee]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 242 907 [0xc28538220194e81006538072ba31151c8072f8394c1cb62aaa28c0e4b1a0c886072ba3114e01ca60e4f15401c96d067030d94030a4186d250c36500c2d4aa60c,0x1a8ae2aa2b82aa2b14236a8448b69406072ba30391ca1821ca60da518201c9e0da409089d4e9b294329c030392c836018900627728437188b9e418c4b1291d30,0x8bc240e63549fd541b42d11ac05e3b3407b5460abea0a103515c554570508]) (by decide+kernel)
def stopd7_39:=stops 40 [0x4b9041725d857822e42bc1177e035e3e4106bc7ce60c88dd0cd0c88f90c8851f28af17b98313f709bcf1ba4de78bd0e30cd276e06693b50f17be08173e0cb4bd,0xa862ee706147c861460f99c18bb04184dcf98c0831f2083603e5a020c7c820d68f9480831f20834c3e50020c7c820c60f9d80831f21b0176d03176903176082e,0x1810c5dd40c5d9978ff0831761ce3f8e]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 329 920 [0x9c103182209c103183504a764110c5bfe3920844a7813906093886206305c3100a01118e484e21b8a11a0aa37e20183505546fc5541299f40196882025c936a,0x2b517f48898688030a02f29e6da280a43a33e5a3a0a1006638318241899cb97c9860881a96d435541b501461ccf968a291f40196882835e35049de4423d43442,0xa86aa836c62052862142a8aa555a86a1b849d4416a00c141a0d442803106e22188a788163822183188a782b493dfc1129e]) (by decide+kernel)
def stopd7_40:=stops 40 [0x6446ce60c88f90c8866cf91810c88f9481911f21914c3e5006447c864460f9d81911f2882e4bb0af445da2bc5c864578f91c30c88dbcc189bcc1911b61866cbb,0xdb8bb0c65e5dd60c5d860e72ec32649761931cb93c10c5c864c52e4b2c317259618bb0ff0d78f90d78c1f21fe18bb441725c857a22e470c3223643223933e730,0x702307aec1c08f51c0851f3407f1d80b76838b70]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 318 926 [0x16a1a280a30f5948065a220aa6382218201899cb99ca860a19c0da82211e3040dc74746a28a2700c120c40ad7650201110264322843120104711a0884710352d,0xc409328e954d5a2081a605154132991c7a88ca64453c4b1c12a162aa67289007b4077fca26a9928b2838fc9a6a7936d110c100c288a782b493dfc1129e2b508e,0xd42a85103a840188514e2108340a09063a21462d7a04831d10a70c107027b6a3a681a96a06082114608840190983510a10c84]) (by decide+kernel)
def stopd7_41:=stops 40 [0x6cb7a038b7a03811ee39216e392023dccc47f1db8b71331c4f8e845b8eac5b8e1d52dc74e147a8e1460f51d38b71c0881e340117a381603d5a0e047a8e0440f3,0x8e141927a88a8e2dc7020b93c47021373d630e047a8e043367ad01c08f51c0ad1ea392023d47020b93cc702987aa01c08f51c08324f51bf1c08f51c0851e2386,0x3951c1926b8998e25c4cc70649ae386ecb71c9965b88a8e147a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 359 921 [0x188520d8060d40ea31a9d4827114848e96c6310a30c0e9f0221885086074f90a0ea711f551d1044208e01d4e0d74350aa075184ea29f18847116a1aea0d78d41,0x1200705d4088071d4835e350450062d66414840aa8681d661080eaf081d4200c428475515e83aac0284238840b5e8120c750842bcb681041af141396d1062142,0x8410208e097e6bc1a81d5e353aa310a40c0eab02618851060755810ebb11f551d104056b320a42a82aa1a075f84203abc27506c4811c0ebb092bdd408075b921,0x102923891af42380759]) (by decide+kernel)
def stopd7_42:=stops 40 [0x3e4156007e82f45ece0400f90588b90ef1fc004097e48817618e3f920c72fc94c2f50122f49182f76122f490a2e4902147c8e4cf2dc719896e3aa16e39334b3,0x82720800409fa48817248684bd1e7245e920c72f68122f495e2e4902207c820c72f49020c73f4902bc7c921372f63122f49602f5a122f495a2f4109497b0810,0xd0100209884782006ea4040]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 450 944 [0xe95f52d88d524441546ccf8d418c519af4b549b6e4d328c62a8b7390502b2e98c42aa09a9c88f18505181e54200c42851c2ea128a02906e30d113a8c310a4281,0x28d83e3ca79a20a2206da07b2a4119948d444196fd30e6606e22601e10f6ddb5bf54c3c03044739998f482b680312990281a7a60c9db10d01519ec11a811aced,0x4113a836ccf8d41344615220750a57dc93aece265123a15f54029eb920941541056f720a0567f318855446b7258c74c1007950b20c111c10a0193f9bd6252c5,0x6d67ddb797e9d4d98ae99a96c09310dbcf8820aa082b8290502b4698c42aa21069dd326c53ed5b64d20dd442385a93f8dbd7e52d1228e175e94501422999aeca,0x619cc2530354e653a10c40396c2b9ba9730dca4c3d043883]) (by decide+kernel)
def stopd7_43:=stops 40 [0x881dac038cf19b7181e334c647f3171fc008797e53e3ffa29f2fce447f0d7145ee21b1277118a93b891173e8517a1ae3f823132f4115097a0843401fa083bcbd,0x2bfc0020758032d2bc51c015e28fe001dfe004c3b7c003076c26000ed84c00184b58560076b0040082520800fc9da0800ad9dac00603b5a300076b04800ed607,0x78002b676b00065a768a3b000768a3b0f0012d602165688b80]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 285 963 [0xd8310a8c4aa0aefd3a2dfea1a082d46fe500c428134930cd4c103455414026a05206086a609acc62142182b849050234891a8821edbb6b7f4987c6154665046a,0x120e26503013133c6144ca4da8376735e16806179c5186c6a5b10c48387910c550aea036018ad10c4d275e5b279af408830bce21890cd4899c0db252018c9c86,0x93a8ec3da0b40315a21897c86bc578535e5a0803112768213292ea03416bc43443105a2189a4ba6db2218ce6bcb4]) (by decide+kernel)
def stopd7_44:=stops 40 [0x4954015e800223b40221474e6004788bb0007688bb0002b696f80040e9f0019aced669f000edf000cb4ed147f000edf002d1da93c003b5878004129f0007e4ed,0x91e2b438c00a334107180336e0025133ee1378033ee002067dc0028cdb808019a00944af26f0057dc0400ed0028324ed13300478dd802bc3340183b41066803a,0xcc00f19a4a678ad007b71db5001e3b61003c76d60078edf478ad9c00f1da9001e3b4]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 310 973 [0x830d8861b35e98c54c4cdcda2339dfb266bc13416899f00c47233418953b4050a2809af0429a49693fc6227a0a816511eb3e36880a28c2da8832d10c4838c98c,0x484cf516c32845a88360cf5106cc31a79678c4ce4d82436020b046c1220537a6c87807e18829b00c51880dc030db333186c14cd4ba80f70c362a86c132970cb4,0x437536198c36cc4f063332ce1b50d96d45503c670485020521066a59d3bb350dc62633510061ba86c675503c4084284206a0a6499b422cb641086210061b66e4,5]) (by decide+kernel)
def stopd7_45:=stops 40 [0x4aa19a00ed2550078ed0e30cd0066dc0cd0066866800c93b402220748e1804466e60088cdcc0111da900223b49222b438c022336e004466dc0088ed0cd0088e9,0xe3b73000c6784380dc7584389495610f5801d610e216559e19e2b442cf15b7001e251436e137803c86dc0078821a00f1289da4de00f1da26600f19a37600f1da,0x165802b42bc1003a42bc1003afc000d7929c41af1da08006bc94e60019121a19a003224a49064476800c8852520115]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 375 978 [0x6094078a1040f5b6af26e314607ab8362291b422a81f182ef503d9c1ec6483d7c842041eb60f57196481b408061b101b36094078a1042e9b26e314614368186c,0x9099ea2110f6b099d0aa6c120188364189a691033807e18cac86e31969670da86cb4106c12d920c4ba6a200c36a1897c9b0480628c406e5ba86ea08061b101b3,0x5a218c8cbb720996486e07b9aa07b782d12dd263100a36d92d11ba4d464a4428c4b2c98c46af20c9c88408d826831269a979ca063a1bd44618bb4880319490d8,0x107bd92291035386948e4484236d98c0f7710631f208cb26a07bba310846db3511ba49863212ed4a108609b0486e2101ee65688aa0dd26310203dbc]) (by decide+kernel)
def stopd7_46:=stops 40 [0x5a4a52020019292418a9240831d2080069894a004003252080063094ec04003252003603ada000c75a40018eb2418ab240831d678200ad04002e4e904002e4eb,0x18eb0065e57c20018eb001ce578ea800c75ce001852538831538830a3a40061461299c0031d7883156080061374a630200192904003604a5a0200192904003,0x8af1d200322bc948e1800c890bcc003197980064485800c336758c0800c75920c88eb3c30c55d4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 458 991 [0x1852da9ccca04297c968695438235d9e733eaa23da3d8220ace550e26f32137312998cb64294793d4a388b484bdfbcc8e7c830521172536c61505a247c832d8c,0xda67c744bdfba97f34ea593994e931167bf8d933ebdfb0a7b3df3b2aa57cc4ca4430a05b445d4f7f05267d0062a6ce2198f514632768863a6a185670518e9da8,0xfc886026618a14820d85050a45539e910ce4ed20c455de4986727e988610cc830a13ced1433d25064b4219a0d420e6675d2018473a855d6c851b44550f50a1c9,0x30437619895051ee255b18a30b6a8623249a88832da85a8aa1bb4a70de60df48062b4dd0576314390469a3750a14286acd41967a50b07a091e26450a5204229c,0x28b38ebbb918e658c71a411b04820974325a8ea2630578f208013568a2c827172e3cae52410d4422bba90532d0428c41996d4eea502151a4b4350]) (by decide+kernel)
def stopd7_47:=stops 40 [0xc9a53980064484e6001912520032219b4a46040064494800c8ad252900064494920c88e9001914c4a50000c892900191184a76000c892900882e4eb0af0088eb,0x24eb10b0c55800c98e749e0800c74800c98a74965800c74965800c7587f800d7929c41af1d20035e309487f800c758044172748578044748e1800c8909001911,0x3810020918e0400c24bb070200928e0400525340015e3806039da0e00738e10b2bc006dc75800c65e75d60018eb001839ceb00193]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 395 708 [0xc081f840ec206e10330205e102b4ef2201f560fa70cf25e90f5f5a080303e3c33863906200f8b1690607c38030409cce28c55101f062d50cb403044504032769,0xb549e24c303ead1820de53c4820d61b4420ce50e251eca1d898c0fa70da08318417c20b61057200e5b058c44f105308279007af97bd10523af28412c208e0410,0xca87901087080397c8f2892548a30420c20fe120e472e46539173ccda081f840dd254a06081d840cc418205e0107b46083b810275a2867a129686a1020e60102,0xd50424c0811802cbd1842488424c4d33181ff630c0b2b54102303612210610732b5082980a020fe108f08413c0892e44412c208e28790100c104316925c88422,0xc605df854e021460109f10605db9da96c430426c3a0aa3b511b0b685c1887a24408101716c6084b82d4ed41027107350404c5a018810201e2d0c39ac0c4202cc,0x54d796ea229c42a82156a8214e1d00c41ba88d]) (by decide+kernel)
def stopd7_48:=stops 40 [0x678e8400e71d5801ce3bd14e3bd1839c70ea8039c717f94e22a0051da3a70014928e0028c24a22a00af1d3801ce381002090d00400ed1c08060495a0e040125,0x9500e0401251c080064a4a37e381004947020029211c0066ce7a03801cf4070200938e4800e71c9010049c708594e39344a700662578e01b8e71c252578998e0,0x1151c00e71c08005ca423810013749630e0401251c0800cda4b4070200928e0402d24a3920200928e04002e5231c0804c4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 392 991 [0x85f9da8213e50c10bb1af1106085180ec974c30427c229c042dce8216640eb3c8f88a74238216612d79dd2ed4b6235f5042ad5042bc3a0847114431da88d85b,0x821560da65e5d41a0e884d99bcf396b4d442010bb20429c6c11750431c8430c0225ad26c52cc48f2cd474362942420750310061b666631543ae5da8214604538,0xa70e80620dd446bd1e12538869a310a30426c3a018794ba1b38394235e1b110cf045af10cf738861b56ea2a0c4018e9860865874430e2930c4aa24075488371,0x86087ba311af010f3021aea8215e1d423821de12d79dd2e86c2fd0a31021d601a821ce17410201821c67554d78afa88a704839f930c10df46210086d810d7541,0x441821a611d92216e74043bc81d6791f114f511cfca]) (by decide+kernel)
def stopd7_49:=stops 40 [0xa329c7004cf39c70033139c75400738e12929c72668038ce547000c941c4cc70031c4cc7000c941c70dd8039c77a0c939c72658039c45470014928e002832525,0x20076865fa2bc32fd183bc79c1003b432c915a1964811da19648af0cb2408efa80028ce78c080051a4a901000a3495002001469282001462921480028ce710b0,0x108595a0842caf4c03719f5130033c7a4015e3d200c1df1812600868af820076a00498021a2be00af15f0400efc429e56b368]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 181 1070 [0x432c3a618bdc10df2652f24a862146087f874421b64ea5e590d82146087d93a021ae0da79a5d41a1b16bc10ff2043ec840ea062a89dc95d8c10d310628c29af,0x22161495d084312be0622d042af87e186c441c909021103021b1dd21200c41b20c77b0c278aa5b679b75c329c4035154b7ce26dd3dd95513a618a3]) (by decide+kernel)
def stopd7_50:=stops 40 [0x2c7788e802bc4741003bc7fc015e16a0051da16a0801da16a0801de008b4af0cf0057849820074b20400825230a0801dac8100b496085902bc42cc15e21628ad,0x58ef0038a57801c53077d20400b21a080102c94c60400b21a080602c96b40400b25a0805a2c9608e820076820040b256801002c86820060b25a030163bda00,0x4e260af2711456938822b49c4115e31a00b19e16200b19e29a00b19e2a600b19c0371633ea002c67c2]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 297 1090 [0x1ff10cf22404b53a8830467953ba4281d4cfa884a90ba1e348865a009828dc2518e8a95c42fba1229a8c5724c1463a82f8216940a08409d101770a16a04cf188,0xe6c86cb441a7e6c941699e5f2e53a536d21d00c485033cb94540ea05d29a9e54ab579528e36ed4e84f0b43608abc9929063fe3a99fe44a7466da43a4f1d40803,0x103109c3103a328c7423d00c47aaa2775e6bc032d12270e48fa16ba0a980d41568ff9e748874030130934bce940895b34d3a141d39279]) (by decide+kernel)
def stopd7_51:=stops 40 [0x204af0029257a404005252480103ac006395e4800639df409003bc9009876a02400ed2400c1dbb09003b49001474a02408025a481001494a42400ef1a70400ed,0x68201b8ed40080104a41000a53b41001293b41002313a43641003b6102007482ac00ed05e801db381003a41620074820045e77022730077001052bc3bc015e00,0x2402d1da909003b521204012d1790057820046a760215300760fe82007482233007682253007]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 396 1102 [0xa251d14d531479e799b0e9988280040c0836218253d193a66168507a6607814101b288620d9cf345b0f628921b281403044be4cda8186c0a23d9e06ed0f7710c,0xf5330c010302421210cf690cf3e59a3601e7a1cf374debed8b4774b66c136623d190124e502086d54673a5700f1d1029a19f77488d85b20c7501b075933a666c,0x132199ed4c862011016cd2100b5cd77ced2baa53361e022382ea1b2d75de930f55176cca80da69981e2171890a4ca782633db3cdd4d33a4cddb11a33cc1489b4,0x517bcc0f41448f518b3e26ca15e29423de490df9cfd8ee867a3cdda1eef511542405550de388551d1a81f1802068c4200c4ed4b4b62188363b5176094666ff2a,0x103]) (by decide+kernel)
def stopd7_52:=stops 40 [0x4805e3a49020041290400684ed240800d0a5a3ce481004b41000c73b49020018e96d02408025a48100bc94920026e76c62400ed8c481004b4900c076b42400ed,0x2404012d0429256a40429276820029276a404005252d2570400e58c0111da0870c019b981003373020076920040e92400684ed1e72400ed240031ceda04801da,0x22610066847820066847820076880822b44041003b41000d3209493a820076a40400825208006d9da901000db4b41000813b63]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 459 1003 [0x91ad218ced046ec089daa15028eba4106c43108db96e52541b00c1111b36e32536235e11ab140f0115702036234e1020468c233e119b2056b90d595b251b0a5b,0xc6788c9846c2d90623b3910c422206299cfb290dc6242366dda4a6730551566ea0362775e08cf8453c53623864711bf0e9af11af0229635a4a6d1af011ab08cd,0x5250ee608e98473c5118dc88e98478c23be406c469c08e98423b611d708e98472c92e9226c4ae52050d93f8239e11cb06c49ccc471c02286042cc237e4234600,0x1381917767db76d371187023ce03d1061b40188030d9dbc88105823849104399bdee43c43108b33608eb92119333c3667e30441c50ee68eda4106c43108db96f,0x6aeedb42326cf96f6f2023e605ce49e6f52817440adea447bd5174902ba6c463d6c5a3ba5b36238ee21e6a1d00c0f423de2340e806087808718282316047ac8d,0xeee442042a821d64177c94232e361e4186d02423f69fd023ee8c408cf8061b4248f40c10e722883667d01b408b899113c679682207508f981]) (by decide+kernel)
def stopd7_53:=stops 40 [0xc044e600ec044ee00ed0462600ed0400414ed8c080082a5b18100209482001ca76820054276b37822b4b3c1003b41086803b41077803b4b341003b5a02004121,0xa00cd115c400edc40111d20050d899a62a00519b3b1003b6b001476fa0028edf4005184b4006b95f38006b9de005148fc400c1da006c48f1790400ed04008bce,0xe44015e78e008f4530047801751476800d71476ce001ae292d3c50028ed0028514cd1d30028cdc4006c4cdc462]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 306 991 [0x5b10c41b1daa12070210f717fca11b708d98d8e6339f91206088e0ba86cb5d7711a70782120307d1847fc90215e0ff323601e0188112f3a02216611a31bb65a7,0x2ee02d24042dc091ba422e62d65da9b0c9ec6200ffb00620482c1bd42da4db245cfc822a85cfc808c192154746a07c673f3181fee41b1080313b511b074444dc,0x2016db24030401c818242e02b24409078dc400c0242e2b671d1a08a18484c0574d4db2503106c0af910241e370fff5476a1b8ef18217641bc609058043743a02,0x622d88078030d9e8861b64e412371d0a89010bf0246e022ee0483c054cba811731ba041d040a9cd4d864c30ab9a8]) (by decide+kernel)
def stopd7_54:=stops 40 [0xc00b095e16200c1ce4f200af0060cccee4d30060ee303005791b802bcc04015e1b30801de0043caf0062257fa001ce778029f2bfd0029f3be17a0077d6f400ef,0x8768a58218768a5821877a6c8c2bcf24015c0135cae009aa57152802b8c2c015e31600af319005798c80dc77876802bc3b6a003bcc5c015e62f5001df500103a,0x15f0430ed049880c4ad0024c310d0498c0c4b53601877b44c30ef15f18578a58a1]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 253 589 [0x63108bf915d0101306e5a91b2af541920eb3da20806a20ddd10d348084b81079181a86a8ce7117b542886399c74105b18218667121b1b2d4574dd1e26dd770f,0x55117f8a30460c0243e8c41b00d3354c704ea0d20c4086581d04243a0181a5e747d66335e5b5b350c45a202e20c4ad00cb50315a4198e0198e818b1e30d81503,0x122b21d4084adda0edaaa212270ee24464827e905b750ea4218202e881102a8e82e7]) (by decide+kernel)
def stopd7_55:=stops 40 [0xb50430ef22d18578678c2bc24c10c3a59022031291850430ed4db8619f5130c33e12618778f48c2be9024c310d049880c4a63024c310d049b00c4b5a024c312d,0x64341101859298c0861643416018592d68086164b447410c3b411018592b400861643411818592dc030b1ded06163bc474615e3fe30af0b51430ed0b50430ed0,0x56080c4a469c10c3b454410c3b463461633c2c461633c53461633f70c2c67d41858cf8430b1de38a30afa40861]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 266 1163 [0x5051f3fa77014b3a36a01132a80998e8a2b8ed095c4ed50aa21dbab538c74d7881531b49fba02c664d54568060261a695b44d084ea28a2d044d14772828a16dd,0x4c24d08f10db34d1f3489d0a4f03cb410d3772828f67942dba540ea121014b23dbb53b6881e08a2ee500c7fc4cf0b6ea0752a96aa88278cf27f4eff04ba219f,0x57422a66815d08c31d0418e08103a6bc40a9a0b5d0058cc9aa8ada853e6900c]) (by decide+kernel)
def stopd7_56:=stops 40 [0x822480c4a453410c3b47f410c3a411198c3b416e1876a0044062520829461da088c461d21b20861db0810c3a41561876ce0430e910518578408c2bd202143129,0xd0430ed680880c48411308c33423c10c33423c10c3b4106990189493a821876a40440625208606d9da9010c0db4b410408c3b52080823b495c10c3945e4615e0,0x86a461da0842480c4a4f2c10c3b4113b8c3b410828c3b63021051896c6044062520839461dace208ad2cf0430ed0421a30ed2c]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 282 860 [0x552a815a842046a46838f50d04364186ba84ec2d363101e3a8442f96d5441a0248e7712271a53878d447a166a46c1dc3e30d0b6d14eee31d10a076d8861a086c,0xf42c112371a8d83b878bb3fd4124f3a245e34a7b66a03506c3c34146234408d48498c86a246c2db6024c6140ba21024be014281db6092f84ed4413fbba34550d,0xa8ae5b00c34e4032da10aa1aa30d0da062750add4481d11257091d8d8c4078ed508898351a088]) (by decide+kernel)
def stopd7_57:=stops 40 [0xc62c615e1da30afa84061d62c230af0b13030e7279185791b8c2bc43c615e78e308f1751430ed1430514cd1d31430cdac2861da305148f1790430ed0463630ed,0xac513a087ac9d043d64fa6d822f5a0a5823d536c7f682965bc21cd2ed9d47f680a5104c423c14a374f3c1103e4133997b0814a3e6702947c8eb9018759e68c2b,0x2be66a5f867a627c24c1263659024c41191850498dd1eb204f8f59827c7]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 231 1174 [0x89bca29cc30516e8422d40680ab7bfa86ba02e68704b7b50d45df8544b4402e604834c7371c0db440281d370da8e904c80b1836a28cc725d0dea1a80a85dea5b,0x25746ba57126700826bba093585024ce0b5026742aa0a12670a4ae850062574284ffeea8c403fba0a31d4018e8065a2b5229c3405039b0d45a08268824538686,0x4fc049bc63a126f]) (by decide+kernel)
def stopd7_58:=stops 40 [0x720930409fa091f4bd15f0440f90466a5e8af823353f4126dc6ea0049882320930529ba1b20931bb081263e41564c7e821e92f5308293e72e3fa60812fccd47f,0xdd1fc7a5374bf0498414dd8c093082a3b18126208c824c1ca6ec604cee6e967824c6e8210d4c7e823972f4b34126375a024c413108f0498dd3a9045ea4049882,0x679627c24c11636590220591918b4c4f876a627ea26206da616127c8dd313e9843cbf4]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 235 1160 [0x237c755dbebf80c60fe86f88ffe54df1050af048757ff4274d63bd4b4176315a8d63504411dca00a985fc020b00e237ea1502feaa0a9fa9f81039bebfd448d7a,0x105a31d3ee90b411465a4fea0c64fc56afd641fd09d358ee297f0a5a37c176315a8d6294b82b5096fe2038856fc61502fe8050e950fedf10207a8bfa70c5fd3a,0x49cc6bc1093992beb4ae225a0]) (by decide+kernel)
def stopd7_59:=stops 40 [0x930568f90a74808ed0934808f94e11fc33c117614e0881d6c9b02208d853823076b26c08c23a12608c1f2ca1023e537c7f0a7c057b26d80df0a76857b26cd0df,0xf94df045e8c2b6046e826792f46141103e429c1603b5902c0b91d64d816047424c1603e429da023b593404b91d64d9a02475a049823e59340441310a70568ed0,0x1260871ce90a70930474b20cf047cb2044071d290a70440e96414e088252c81105c8cb26c0882320938cb90466e40]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 363 1181 [0xe217a752a96aa88140040e58eb1d5e09801e6574835e3507bf42221829a8c774ef1c44934574c70675503ca4381058b531eeab83ba01102b507888063a02e611,0x900506093a8af3f82605060d30f9fc453144fd9062a804fe755d3bc2d943dabd47427da0ad6810a9d01ed8cb9988d62178b1e9d01cd76a03c44ea552d42358b1,0xc980835003cc6b461882d123f490b520bf1d809828c30bfa88014f2b96e53ea080b38aae438029e744414276aeff1e869e04160fefc46530a08a47efd3a235da,0x9a057d68531575ad6a7ec0315c125713a9089132dd0ae2096e2b808208059d51530111d5bab7a8098]) (by decide+kernel)
def stopd7_60:=stops 40 [0xfa24a5f8928ff97619eb89f6c19e4f8678e395e14e19e57867982dd9ec7f0a78457b26d08df4e1045e849825c6cb6093046c867822e433c24c11f273612608f9,0x8864fd3d1045eb40b5047a90c8fe16a4325f9e88fed02d4b76812c4f85885a9635c110c963f4f441163f5a05a822c9a85a88e823f47fc8b4bb125845db3f8fec,0x1518fe10258bf2d11fc474b44bf056081646469c116374544116374110c97a16a0]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 281 1194 [0xf8ece0bd30b577e28867511ac0315d0262f10efe135ad0a68efe5343b5ec4418802830bc78f1525009fce889a393f4cde79731003cc7b92ae81156fe3aaa3a0a,0x5ee81059088bf10df8c751d12c57bae8208670423b7fffd442b8aa78e9ffdbeea751c103389ff01635b537f0efd0801331d00a663a044cc740a998e095fc982c,0xb4828630059c083fe040e7fdbe84059c5f9af7fdbeae810a6695ea85214df9ff3663f823ff82e5e5d5687f117e23ffbb18877826fabdd6fcff9f31fc154ffe09,31]) (by decide+kernel)
def stopd7_61:=stops 40 [0xc117a23a0881f208b44bd11d045a27e88e82205939045a258fd1792c4f8208920591914d0458dd05b8b1ba801102c8c820a52c6ec20458f90558b1fa08714bd,0x84902c8c9e5822c6e821052c6ec60440b23208394b1ba08434b1fa08a8cbd0454658fd68088164c52022059390410258fd8c9011647521d4823f41104e53e5a,0xa840b1b62c2589f0b13058d72792c4f8cac22c6f887962fd39c7f1c54e72fc5e4116374118d9637410d4963741]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 290 1096 [0x6f8af111e342efd32bf09568471d6f868d20a06fa04409be29be23bb2eee6b0d7b7ff0907446b8a2d1a8248e2bb81e28777f6f80e22fedf12431758ed72120df,0xff9596ffe7224a6288e3b5ca4837c771a8249e283a5b1be3bdd117f571d6fe3d1ddd7f7752f055c637d3a204df147e328a7c3b7c7f193ea90492c55fe9fc94eb,0xcf8f68df1d49ff757e93df9cb4dafff5b2df04eeba1092d876a6b0421db2206fa11d0ad026feba6f88eecbbb9ac1be3a092b8ba4c8842bfce41d0126b0a01c45,0x52fd26d13b69fa48810ce638]) (by decide+kernel)
def stopd7_62:=stops 40 [0xd2bc105e903a4105ee03b5a020bd3b4105eda3b52020bd3b4105e903ac105e983b42f7015ed02f4af685045e8eb902c6d9e69627c62cb13e1da589f0eda858df,0x59821494a422f2f920c497cd123f826872f5a02b0413108f0560dd056036cdd1a704b8dd1a70440f9049d25e8d3da2f520d397b081583e411e997a9d23fc20b,0x5984097e90111a9f89010a99f8802cc11da9010529f89011139f89010a1874a42cc10a3a52]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 291 1198 [0xa042aa127196a04c15c4b710c449da20445a8ae0ea14663c2a7447db2f4089d06d25e80335ee18504ef515a618ae028112044eab4020b544e80506011d7bb6a,0xaa2040350da3823f828b7515e7fa833f8a10bffff14240a042840996d3b6d45714c0f10c15af8c12d98a05510a15c100c4aa3ba018cb41021568aa889303cb41,0x27ff626a2422d43a214616a3bd503f8bc100feecff683b885fed4018688362]) (by decide+kernel)
def stopd7_63:=stops 40 [0xe0442e7cb610527c257017f802b4bf6812a5fb40ad2fc10528699f89d63fa40b320f3ad8240b33b4205717ed8204bf0810db2fc9ec204bf0811872bc2cc204af,0x47b65ec204b8f96d0811f30812779f3093b411f308119c9f30811ec9f20ab2e3f5b02ac7e82ac7ae7e82ac7aa7e82ac5a67682ac2aa7682ac2aa7ece042ea7cc,0x4f50414a76a79822f41113903e53c4117a27208c1f208254c1fa08c0569fa7ba08bd0d96c08dd0]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 309 1202 [0xa23585bc6a081e25527e85a470f07fd08e36d08e88e36d08e8062b8a00c1102608839c9788fe0ebc59f1b404154113fe0233fa82879e0edb48a85afa8a3ba09b,0x8059e2d4002a60a06da088054c1a802cf5a038b1c1541770747771046a03ac79b5407bb8088e0b0da016307ba5b74058c80314e974054c8a02c63727b7d453a6,0x3a081e082b5090857408a062b440ad140819d0ec274498aca840724c0f2a040474d608eea5a3512020b258f11b95dc36a18cc3c2bbc61b686]) (by decide+kernel)
def stopd7_64:=stops 40 [0x9e4822f410a9903e4115297280104a9ba8010569ba0b72e375b02dc6e821ed2f5012d97a801105c8ca06c0882320829571bad810529ba0829481f208be4294ed,0x4808624fc481a640f94fd1f5227e97a7c608bb4fb1fccf4117e7463f9f08fe67608bf3a11fc5e5713e2f27be5fa7c8fe9ee3f82095207d822015a7d82235207c,0x7b821873b43dc2cc11da0842436cdd48088bcfc48089ccfc8c16608ed4808394fc]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 327 406 [0x5be21dd4425ee755d1c1780975bbf0344bcc025ceefc4bbc0897585e06d3a7f105f80a12e763c0da34fe0785fa1044bac25ce13d910ac16add2b836ba05a9688,0xa37c41056882a88b720c5704495d098784c2c6b1183096390983909799022322a304c0c09778444640f15186c617e25fe130720341303542fc4bec25fe12fb2b,0xbfa6d22b4e96d5456912f4e85a9479a86cbd02a7d41074da52b1d1e71d102154fa820e9b4a563a3ce3a210a6d2bf8903a2108979a1edefe2225de11c6defe90a,0xadcba214feeeadcba8b73fdadf1277588ee37ea0cfe2b43a21460963aa3bd50adc8bc102b72ecff683b890]) (by decide+kernel)
def stopd7_65:=stops 40 [0xa16608ed481660883d2948482cced481660882729011079f20820571fad810409fa0820436cfd27b041027e820811873b42cc10409da16608204fd3b94808ed,0x6822f5202201b69c824ff0db375a2d2023b4e6d2023e5213d82209c8c293d823752022030e94821870db3b461410c39da1660881d2902cc1104a42cc106d9da3,0x4e52023e4123a97ad2608bd1c9485ea75822f5a44117b492025c8ed26c90123a9096cbd480882e4e5b2404413948d1e08ed0413e1b66e82201b67cb4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 383 1220 [0x87429ab449d9fc4a69823f94550dcbd20cfcfe2842bc870b47452472ba0aa0887f0111d576fafe02841c1db682c616a28ee826e7f57fd5351008ff6c43694bed,0x88d63fad749d8869a3ba16a7446fba6b8142d409a1a890ab63681452bba2aa21dba811408b750d8260b055b24ed767f45a83fa07417a3ba09518f9fed041669a,0x5041fe31d97a0059c21884f9db8574565044ed50a32d40e8fe0aedf74699d0cc0c1c02ce29f51be018382fc403fbae8a64982b820098fe0feb1e22750cbed53f,0x75042620b500e09d4101fc74481074148538c9fc41c0f4207518ea30440a146b0b52105]) (by decide+kernel)
def stopd7_66:=stops 40 [0xeb40415a7e966b6046e8269b2f5a0220b9316cd01104c44e415a3e4726d17ad3208bd08f697046e847820e537423db0237410728699f8a020881f24ea09a54fd,0x7e82c015a7eb53822f4b3db02374135297a0843571fad810869fa08435a8cfd0421ad427e8210d69f3b410869cf9da08434e7cfd6827208f96808254fd69d045,0x1ab410729dad5608bd8c0839482731811ce9da0862481f2a0608bd0431220a7ec60431241398ca0608fd04d525689c82c07c82095c0]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 318 1231 [0x423a02038a636d08e80d45735820d4b4408d45f985b0aed45f9db0aec6235a04468216c60bc46fff11b5052350138a1d1140fa968a036a0a00c5714a32d4220a,0x9d1fcc9315950a073f98795031823a6b047752d101c61ed7440aef505dc1d1ddc41403e3cd480f770111c161b048a1eeda5b76d6fd179481035541b4d6098db,0xe8207820ad424215d02202ce1a96d031217f1111c0a2c204bf8ad62ea2ab88059ceafe0eafe22b350a311ac4204215a80f]) (by decide+kernel)
def stopd7_67:=stops 40 [0x663020953763020ad3741082ae375b02105374115397b19b021054763022a73f6312d97b181105c8cc66c0882320839571bad810729ba0839481f208e74394ed,0xa5e99f82207c82095207c8223b207c825052e47241103e41100ad3e48e41103e44e410849b2088bc81f2d6608bd044e640f9044eed6276822776af3b6309c823,0x3a1045e8bc825c6e823df2f45e411ef9fa9f208bd04a0e5cd20412a6ed20415a6e826b92f5adc117a9ee08bd04d6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 378 1231 [0x135b0247ff1780609b18059c06d45626d60135f28ced89b38113630bc58267f105f80a135f63c58667f03c2fd08226c6135f002ce10ac16add2b836ba05a9688,0x500ab807cc0196a137f2136b2001f3039bfa137b026ce1007cc07839bfa3630bf137709bf901a09bdaa17e26e6137709b995adfa88404b3041d106f8826de77,0xe1c20da5b888305e20d44281da785b34c1136705111d05ba4ac4e0c8b710ae20d4135a1546f88209be209088b7154421741103b50dea3b183f88d621603e6134,0x4e0c33f8ea0501aaa5a235d502741a8efffd2fe2103a8155003cc6b40841541a880310ec4038063bd4140aa82f34b60d41136b5428aa5ba4ac4]) (by decide+kernel)
def stopd7_68:=stops 40 [0x22b1466d6145a676d615514768aa8a3076ce20d2bc9f45148f1d327d23c8ac5148f3e3045c824fb2f4cf4117a74608bd047c25e8e4823e13f4135d97a67608bd,0xac5b8ca88797f58cccbe0d910f2feb1f297d08554af8421e5d99e8a2f4cec517a41a2ea28ed6bd1751476ce20d14768a27d14533474c513e99a45628514cd1d3,0x18561553b443d717ed843cbf11110f2dc43cf5cbf3d510f2fc43cb4caf15510f2bc55443cbf111]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 245 1249 [0x61a1388240e0e938862671a8bb309d2cd2e8dfd441a1e04a97a34401679d163e329e7ff4ac5d104519fc75028da881d420ae6b0411d48471f194f3ffa562e882,0x4021604cf18817554402c6b6de37fbfd4176d37f741be200c7fc410153464fc6a1b1d75bf30c130c112108e93d411201271a2812cb3af40bb311edf510061b88,0x169383ebc041541a81fb410153080c1c3bfbb504e7881d37]) (by decide+kernel)
def stopd7_69:=stops 40 [0x3fb638fe1626171aed8a3f93cae27db11b93f08254bf8415a5fc246f2be128497708cccbf237845dc23e52fe11f397616358b76c31fdb06b0aa9cf58555afced,0x5081b61db5081e62c2b89f6c2c24f8768b096e3162c25d852905c6fb60a5206fb6d8fedb23fb6b8fedaa3fb698feda23fb678fed9a3fb658fe8e63fa388fed92,0x20095206fa02015a6fd420b8db6d]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 214 1204 [0x4290a20cc70b44c7a828e2cb0fdfd4dfdd48e51a9bfbaaa142d20cb5be2f7fff25d46800a9819d7f47dfc769ee807bb1e32d31c2d13a02c635e24e2a8ce02c6,0xfeaa007fad0efc9f89c7804e2c77e3fe02e6742d01733a5017314068d185f85a2018e885a8552d416a01a96ab7882d040352d0a00b19545bf881401632a8b7f1,0x272e282271e1393152389c5adf7e0884e5c77e2726045df8]) (by decide+kernel)
def stopd7_70:=stops 40 [0x93f502b49fa85aa5dd421d2f43b5713ed83b49fa8dbe57a50d42fcaf543cbe25f5c4fb625f27d4347f6dda857d450d2fc3b4fa4bf25f3e92f942ea16ea1750bf,0xef1fdbb47f1dd1dc7747f6eb1fdba47f6e71fdb947f095dc4fee0ad27c62d713ed862c9f5132692f9b8f715e3dab89f6c3da4f9cc8fedc3b8af1ed5112faa04a,0x1bcc7f6f11fc5342549f6]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 265 1254 [0xc005cc2d1c5e804dfd5ee8276a001730827e0a4002e639e0ffa052472fcd788e0805acbffabdd37f153c081c3a16d42c78a028b3a0035e14af0028b3bbf8df8a,0x13744316bc556623bf0c79f8abcc01531df802e61efc599886213b680622710ae89a62a609eb00b0c91319314f5c02c321047b5247678c4a7e002e6280622a7f,0x1a9680d4b502082d416828cc1c99a053982082d40221b412a836d10420010b0aacc0313027098abcc03130a72989df93f29df947fc]) (by decide+kernel)
def stopd7_71:=stops 6 [0x37c8fedee3f8c684a93ea2ab89f6f51fc2c42549f]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 38 317 [0x16820b412a820840c62117821b43b66a2]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++(stopd7_7++stopd7_8))))++(((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))++((stopd7_13++stopd7_14)++(stopd7_15++(stopd7_16++stopd7_17)))))++((((stopd7_18++stopd7_19)++(stopd7_20++stopd7_21))++((stopd7_22++stopd7_23)++(stopd7_24++(stopd7_25++stopd7_26))))++(((stopd7_27++stopd7_28)++(stopd7_29++stopd7_30))++((stopd7_31++stopd7_32)++(stopd7_33++(stopd7_34++stopd7_35))))))++(((((stopd7_36++stopd7_37)++(stopd7_38++stopd7_39))++((stopd7_40++stopd7_41)++(stopd7_42++(stopd7_43++stopd7_44))))++(((stopd7_45++stopd7_46)++(stopd7_47++stopd7_48))++((stopd7_49++stopd7_50)++(stopd7_51++(stopd7_52++stopd7_53)))))++((((stopd7_54++stopd7_55)++(stopd7_56++stopd7_57))++((stopd7_58++stopd7_59)++(stopd7_60++(stopd7_61++stopd7_62))))++(((stopd7_63++stopd7_64)++(stopd7_65++stopd7_66))++((stopd7_67++stopd7_68)++(stopd7_69++(stopd7_70++stopd7_71)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 (LA stopl7_7 stopl7_8)))) (LA (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12)) (LA (LA stopl7_13 stopl7_14) (LA stopl7_15 (LA stopl7_16 stopl7_17))))) (LA (LA (LA (LA stopl7_18 stopl7_19) (LA stopl7_20 stopl7_21)) (LA (LA stopl7_22 stopl7_23) (LA stopl7_24 (LA stopl7_25 stopl7_26)))) (LA (LA (LA stopl7_27 stopl7_28) (LA stopl7_29 stopl7_30)) (LA (LA stopl7_31 stopl7_32) (LA stopl7_33 (LA stopl7_34 stopl7_35)))))) (LA (LA (LA (LA (LA stopl7_36 stopl7_37) (LA stopl7_38 stopl7_39)) (LA (LA stopl7_40 stopl7_41) (LA stopl7_42 (LA stopl7_43 stopl7_44)))) (LA (LA (LA stopl7_45 stopl7_46) (LA stopl7_47 stopl7_48)) (LA (LA stopl7_49 stopl7_50) (LA stopl7_51 (LA stopl7_52 stopl7_53))))) (LA (LA (LA (LA stopl7_54 stopl7_55) (LA stopl7_56 stopl7_57)) (LA (LA stopl7_58 stopl7_59) (LA stopl7_60 (LA stopl7_61 stopl7_62)))) (LA (LA (LA stopl7_63 stopl7_64) (LA stopl7_65 stopl7_66)) (LA (LA stopl7_67 stopl7_68) (LA stopl7_69 (LA stopl7_70 stopl7_71)))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2846=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 314 314 2846 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2846) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x8ec17ec858cbf16318578b1802bc58c417f48464bf042325c88c8c2bc008c95e10464bf882325ea3b8fedf63f88cda2f495c7700a8af582f88caa2f441c214bd,0x83b8216017f1021481fbc8214bd21b1f5c047f6ff1fdbf47f1ef205f8f7822f47bc615e3de00af1ef085f8a36b2f4e947b3a51fc58f517e2c61325f8b18a2f45,0x2042d83f82000853b800428]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 486 317 [0x173de50ac0a01853d250ac0d2a11ea0827b6f40188d7515a8c14ea2b0f394815b1ce582aa09e9ee098061b1d8aa0a09d928ac36e44d1bf04c41e520a8c2a358a,0x84fa4ea33ca1514f50130dcb0452586a3d10a32d51855515d41106a42801314ea2b4504d1d9ba00c2822992c37e5130d88f4b7412fa855515814100620920188,0x4d4673c42a8896535eaa1a0992e0a102013572c1421028acd6dfa60c1408423d252de15db4563e30d04d15f85bc50092cb66182bbe4b00c114d13c46cb1098c,0x30d07933d04c48a41885e14fb445e5dc04c0930b5153a24b32799502202a1968a2b287a651421a8acd6dfa108c705025a98e0a36315883d24416a04ac546200c,0x18ae0a25c60a13f9127a044996d19e5416c4509857c93cc1372e]) (by decide+kernel)
def stopd8_1:=stops 40 [0xa442fdc1c7f18d0852fc2c4214bf7051fc484214bd7030852f5204297a10a2861da0821461da0021481de0021451da0800429dac800429dc70214bf0810a28fd,0x3e25784fc5b84e45fc4745e848808fd091001dc122003f8407097e3e220af11f8bfe420bb880041dd100083fa2642bfa442fe20c997a6bf17f1001a3b8a442dc,0x880141dda2217efa215e72217e10384bf08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 777 342 [0x1d4cc705462358a046b140185f5068220c56c9666e5baa86d430931018ceda88531726098309e61b2dd1067a6a30b18204f3a88ccd4170b502f02892313af011,0x3154b787c44506a2012299a67a04f49df25859482e0509d928a04ef92c4b7880a203e21582312514082231c141b5050893cc6a08574554428d4dd0793b798e8,0x70a9069143649e8a74495d9655ed327510891019f73eaa4b052101487282203e14177f50508a43d44124a4b27a890897a03e22de1630a2ba00c64fd4009d434c,0xbd1024638808bc48a442a50304963b978914fa0a709ac70b4d1c76e89cf174f0d7807edf8f20c4ae4103dfba53c422449394c0f98fa9d448a7d423c9e2505948,0x2bb454fd37554140369505e48941621410890ba928545bfc4bea092548b695d3ddfe0180e032fbfa7a07477c1a88aafa90e52ff0a14e7a8ac4e7881304492440,0xaf11ef3e88224ed054731cb4f6a18d2ea39e2e9e5bd05ac8b382995f81fb6d32b9ba81d54b4dc281508a0ae53279fa20893b4151c10c2974a251f10b0e14108a,0x7c4715da7dfda8427f2082845c78498c9da618e2f51ff356828074082fa12f16abe2abf64ddcf65a57257e2840704bf0f6bf14e9abb4cae7e8e38038d41743e,0xa88dcd45ecf4538c1c792c0fa45116fa8514051169a889364c9c5d47412c4130591f14c552de]) (by decide+kernel)
def stopd8_2:=stops 40 [0xe71d1001df100063ae2000c77843c4007587a8de003d4af8800f1db100103fc07e2ff9002fe202007e8e885b8e885fc40c5dc40c5fc43c5ef2505fc404a0fd,0x2f62021ab3f62020d33f657e2ff94a2fe202947ec42030ef181c257fe1857f21857c40430ed0f11be2002077800e12bc07e2bf9002be2020076c400146738e88,0x440440f9041c25e8f8822b417e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1074 396 [0x77c145b1080a2041d1477c96521c9d54dfd085494500f537f40521c2814271d0506e2158a04ef92c104a3b05598ac51861403053120b781f14897a76a148315a,0x6aa5b4a646a14448fee1ea53c7628cda661df81f0937484c480dccfd263b1550a84202a87408e0ed466078ac14dd74c103c5667d023a2258774883d8a1229a82,0x790be7bfba82512491d8280319d9e6cb504aaf36f989148ecb521c53a7a269d0ddfc1970e49fa876dea311d531d8af35025be622137653b4c0f8acd7511c288a,0x33ed5ee4662a735051487420281422e60a0494e32d3530219a150912114518e33a8a7cca620116c90be54083d5525fb0d12e91d826a0ad7383985b7efd853712,0x278afce1e6088484699b64dd35357a4f4cbe4b30f66efec760bdcdcfd3a8a2c83a5a8bdbece5e62853a98a3108279880a21544207b9ba2833a98505ee7a98886,0x291b0439baa84823a060a4ab24884744f3d90ee882065991734aa6750beac3217c9e9535f2613757a61eced586441997c7608e89e55825141652f86c57a4506c,0xb50487a88d3a827a21d60a4044a4f2e25938f9d6cc03183910c4760e4517ea3a66c6466a8cfb5f31cb9829519f4c08664f32d9ba24ccbe3b04c1c825a90e29a4,0x9e7b74d11220c41ee7c19e17dd823c2e7d0942795dab79f9fc55b489e61890783ba14c2fbb048478bbc973e6caee317b9f20c960260b4b3c926c9824ea14cf69,0xea100c417e3108428c77481342126a98062101a61098339a0225127655300c5fa4408408bf48b26ed07a812fd209434537445b38a505f7608f40bec973e211e8,0xe1f561acd71d37612cdbe6ae7e622358eb8a57770eeeb0fab4080a04809c5667c25e8497a481895bba047a82f82775e22707b75123a3da828be3b9f0dea0a044,0x1c17d95768bbc8a2cbae9db259b8cc1587cd623b472a2b3afad94911d7d6e992cc19d9e3d26fb292b0335eb8a16153b95510deb117833b345bfbc52f4ee4d83a,0x1779516558260b2dc14e]) (by decide+kernel)
def stopd8_3:=stops 40 [0xd2f4807097e3e240af12dfc5fb87fe2fff38697e4b23f92cfe2fff0f997fc83acbfe440bbe4e165ff27092fc7cc7fe43e65f8888fe223c8bfe568bf88083acfd,0x85f8d192e97e4223f8d190897e34608bd1a318578d1802bc68c417e26240bb25d1fc4c4974bf7131fc4c4615e26200af082625f898aa2f4b56217ee223fc421,0xfa822f47d4615e3ea00af1f5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 783 465 [0x6b21f426923332526bc48533779dbc0f8824bbaf0440854cc485019fd084ce57290fba2741f7fa8c3c94f279d4f4d75ac4a3b340706d017a0150c347608556ea,0xcfda85f254a918290fda2f920949af32533779bb68be4a95225e64d96e926518192de1f8c10534303207d32528fdfba24322b508426920b66650692d78914ea2,0xd7a913790d787dc30d29ac9d0be4a52a453272be4f7e29899f60a443e22f9229524a6693cdd66e840ca35c60a4f43e902a8812074cf813a045e090629fdd1dd4,0x309d0083b65255c10809ea3b74566bd788aa4b0521f10aa488b14e8cb10a60843e210811549182925334279bacc3e5bc2dc0c407c537415c0310a607ea265251,0xcec8515d7b178694086901cd6aa08202225e20da88e2bb50876693888960098ac9c419311d84c966201044745651e8d86297225f645d3106d460e4f4110c349e,0xe508c6cb47212689c62b41879a92f128c64b4536f402218c9068a50964a13ba10a048d14af61b5116e3b47b16b9a83510a64b2dc2fa097d42d4104b7d41457e0,0x14cd34ac4319d21ce948e1944f21302d467baec115de5884710289e42605a8cf7517c04aaa27922986e58144a4b3be868e4428c67518840a6698874d0218d968,0x9cf112e30a2ba18d9050d4cb262923b153519d0d4c8859245e8a7cbd032609339402649a44d086a642d498e904c9d43be4192910225b3a358297d4550ef911ac,0x8d72d4d6857151880301351]) (by decide+kernel)
def stopd8_4:=stops 40 [0xf0417630ed0017640ef04002eced381765f84041767e84001767700101767705dc02fd505d903f4245505d9bab1505d9ba20e1765eda0bb2f486d517a3ea40bf,0x820e5f883882ec24441c9f5820e4f87488395e31e20e57da5c5fb6b45fda2c5fa6b45fda185780b45780b45f8478be082ec81f2902ecbd48082ecfd0bb2030e,0x7dc417e0841cb97151fcdec7f10727f2f441c615e20e00af]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 574 488 [0x61b1469259837fcb00c04c42b4c62251412bd0bc29fbfdbea12cc9990b50060a62836a7a4f324c630a66137228030939f50697d92cef9067a2804a218e91033a,0x25ba4ccfa004ea20259882d34c09e697f9a88a848e2986c1b4c64650860260204f3116f1b190b512f10c14c10aed43ad24f52255424cb6833d7d92a0e79960aa,0xc409096c2ba96a90371a794084e22a8209a67f9d5447b158c7488b1e098a74f5622e1321cb60cec82b6ce523d8c56912f4aee18ad027508e7184b30d120a84,0x1c3710c110d1b190270101c36a0bff186984e818df40e59fa10c5509d2104bfd412cfcf4646484d1a0d4f4a1f50517d108030a82b3128a21e7b8889a36083efd,0x36a3153185422c60260a60d0481382085623440822b153955142928e8a283d4b78d2cfa8560692e290ac0da8cd488ac2df5119905606d461a41202711a03507,0x30c2889c108072deaf18098a62b11581a2082d0208d62b03724c7da8ab4dbc630c4946b145]) (by decide+kernel)
def stopd8_5:=stops 40 [0xb063caf0835c5fb60832fc20f517e1321065f8a0832f420cb17e9820cbf0831857800832bc004197e6820cbf0f917c5647f1f7145e8fb8c2bc7dc015e107dcb7,0xe92bc3a7515e1d240af0e91456820e92b5907495e103a4af0e91057874aa147684887491eb03a48f581d257ac0e927c63d50a3b463c2448f18f0912bd60c791e,0x162a146eac5430cf5801519e23ea8bf581224fd20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 592 515 [0x140dcafd021388aa08268ba4f3850134576563889c01cb40fba08d35ab5ee317adf888e0b158adc853d9a1e82dfa1585bc434c3112c04cd8a60902128c5653d1,0x44e08f4c5d44df4ad742cfc431c120c1108400e7a697f2cfcf46aa4b4dfb936a7a50f403694283ea74c109522da57436503c7dd0a98c26237efd10c484b62c52,0x62f5bf0110834a18f5158209d08134439d4331c6a089081020386bfe0840818c36a5537e2058c104d6ff825b9a21bf285a039a64b9ac71e476681f6fc4244f1c,0x43b1bf0a7b82b17888dacfba047b4068ac18c5eb7e2f726f482210250c7a8ac42f52068ac440992617c030dea163045764f715a10c56805028a255622ef26d4c,0xaca37e290315c61a7a09d39178b14e5eed17d5ba720217c142fa8ae5e5bfbe305e37124b0478822f45f497955aaf8064bf5c4917dbc4260cf6a5bcbd002649d4,0x11af09e260186e286f2434b186c47b9067a5a86a004c4e9da661887066d1108a018]) (by decide+kernel)
def stopd8_6:=stops 40 [0xc23d60023d60027d62827d60427d60827d61a27d63627c72c7f5813e4f88f8feb02649f5840bf5808bd59609f58989f5830af5800af5810bf5820bf5823ea8df,0x37424551d59be122a8619e12201519ea8eacbf187d657803eb2bdc5c7f5863e4fac1cb27d607593eb047c9f5825a4fac204fac144eac044eac0a527d64a27d60,0x489a27c24550a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 776 538 [0x6071c22bc26c22ac113e089b08f4428522118e87025031ff1b4108a763c055fa1146089f738a04ff82011365504108746440bd1406d4088f043d8a61886de6d1,0xc48889f008e36b08cf045d822ad515a1d08e3046f85e648331c5046d8235c8234d8f5fc233c11461584658231c37e28230c210822fc18e1a1176022dc0884116,0xb89d685e8e7a380475808f70479ade23713ac235c117e08b31862108f6d142158477aa37138e0a1588931f2e811a608af011d6070656b869ea40bc0f108e724d,0xdc48ac243c12163d14120e008fb023868473850483811a0af5846d8230dcf022dc2958a39e8e2090316f08eb1ac553d74403158211fe2df8e0a08fb0886a73d,0x7991024ec7a2ac39e9b991a969a824dc22452b5812660228c125e092b0afd175a503501cd1b890249c12462de123ea812364742f32856122e10df80fea8c0913,0xa0913012f63612ee0973012de096b04b399c9096304af85e6631239a12b61799092b04918412ae095304a78252c37122b358aa8ac251c23d094316f140824fc9,0x12ac7426ac209a70bcc9067a21a13463d3724831b9914133ea8133636a04cb8264ca317a6e1b92bcc8131e484131609870d4098354097f0804a38092f08249de,0x36098b1862108f6d1035b99050ad5a04698261c3832136634f6de73ddd61a8404cb8260c0849986e250af5882826bc0a026adac233c134609930784bf8256c37,0x4df811c3426bc2138e046808846d8267c131e1d156273d1c413862de1366358aa7ae881a2b35b7322137ed62518804e7a3804d9809bb04dbade23713ac235c13,0xdc500bc5188088b460da018df8a0345e64275d511e8061b3724274d18111605e28c10101b6a37e290bcc8688273d186cf4dc98cc7009cb5440af5e38a09c700,0x10278c8568277c13b605010fe2d446b]) (by decide+kernel)
def stopd8_7:=stops 40 [0x226547f0400a8ee080151fc0042a3b8008547f645457f4545f8034a8ee28a8b728a8bf091204f8488a274104893a122308f0910047848a827c204893e122209f,0x1c0151de0032a3ac0065477843805475803ca8ed600151da1e200af0f154578200a8fd1ca8b71ca8bf0ca8bb0ca8bf00a941dda1517ef9515e71517e1150a3f4,0x15163b99005477000a354738e00a8e7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 892 633 [0x305334ea2b46d4451450f85a4553d278e149ee240510a6c41004c34fd44c9e2a99ee3812021413d0526fe44f7409144c79559bd02053d040a0d29ee3772419ea,0xd022bc60a6498b13819fbcc444d350a38f25b4dfe64b3be3af20b8e348d434b69bfcc9677d0220443ad2205e335e22b8c34f442d2104c930593142bd714235c0,0x2229a575162a95eea0a7511e1b9a98b7b9e0cc872124226404965f544f200f5111d49063dcd08111a2015504f77f9d4f489e4963b2718c283fcc42f0403825b,0x9ff145b4fa88117fd5988033d111ea0a01b4a872a4f4a291e36c4a916d2bb2ca24b31839e5cca7444c91d209b2fa738aa234d8065b2bf083988ef88030d11421,0x660186cf4138c102842cc178840aa5bc46a1b3de2664b1d9067a4e2e8a2582358098216cc5c5cf4e7c7323e688f40f85a138202988be71b3e5991f10c40685a2,0x53dd8823a53de0664ba8f6cc6145221ba86841cc1120440887b64428cd7893a0a7da53de0e64b11153511064880a0a13a06a41cc05e09a882e451ac88c616ce1,0xc37698213f5f694ae66f304f797992b35115923b11505045ec964b33198829bf7ec2e7ca3b8c3608f3e799067a4b1008210448420a626986e214420660821b05,0x94c2d9a10c67da537992349ef273256425302b6483101448d6629164142e821b04aa939968215924a6a4594018573a827bcacc9591122cd260186f311ef2f300,0xc74567c57253dc9892c27dd4c71d29ef53da86f3a88f7919c64261b8c74a57337986cf791992b31856cc260c63a20484057310281939a0d88404ac88519af]) (by decide+kernel)
def stopd8_8:=stops 40 [0xa2058ff04a8b1fa16aa8bf125545f853aa2bd902547ea65440ff049951fa296a8bf1cd545f8294a8fd542861da0950c3b43d5515e015103bc02a14768200a8ed,0xf16b0068ee16b1232dca0b596e505acbf7211fd20c7f21f545fb8f8fe31aa8bf71d1fc67d517e162a8bf71b1fdc65517a0952e3f5b02547e82b0a8fd0bd5457a,0x6860cee283065b941832fcd06a97e68becb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 744 671 [0xa0b7d9f4cc0d990a8b54428f41a8688176a1b0e4c48337f991b243920c8ec36080aab054f8428c47854d80a9308559907a1cc5c0cfae613f31920c85f36a4a6c,0x6304437660824fc1047a22218836218df340836c421020207b37598061b85f8c120c3f993dde7c73b613d31914c8ec3679c8782acfd661a4b1d81b02abd51085,0x71ee6b258ec833d103c2add198eec6054f8774211ac17823a20457fd798ba7c8d26b93f0073d14624210436660822fe0aa7eb1a8e9afb73259df42fe211866bc,0x33d258ec6f8557891a45d3c407f614976de80302aac37d1ac17884803108df35c554742a9c1bcd64b3be86f884619af1a91bc8154611ac17825a0823d111d0ab,0x3a6bc4158606a47b22811ac506a14607a3582f15411541c70de3108101018c10cd988110055f8b62046a2b855d80f30ccf982f10ea1d627c50e855d846be8cc8,0x4882b3c235c02b2c1a157e14018283066098f8cc7a88b7da818ac40158e140685a2358244d352de022159a350446b041a96f4846a0864cc1644d28b798e04448,0xfba015d6a815be00c552de1f110575851815c60ad7121488607c5023e920b80573878242b8c28436f10056f8407c02b6c12ec856b85541a8f148569840aa8ff,0x11815ee0af3082bbc22419a815f6042bdc3e920b8f1c8a041b502bcc8110221f49102ee8815de01347d240719c]) (by decide+kernel)
def stopd8_9:=stops 40 [0x5714005f14005794341aa7b94ec68f72800d1cc50aa4b7177285bf6345f94ec68ff2868c1ee5001a3b8a15497e2ee50bf3420c1f600d083a860c615e0060caf,0x2836a5f90a942fca10997e5027cb7a450b7281125f94985fa0285f940c32fca0d997e50354bf1df285f94ec5f94305bec285b94b05fb2285f94945f141857940,0x50016c50014e50934bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 652 703 [0xde0eed113541a6085c03110d495d1113ea24129ba17d828104ea53aa789cb30c4618288304a814c40b881d2b8257440a8fa796218bdb7406886204360930492c,0x48538a3e6b7ccba809892b01c6744dd10c14c04b7da64331081797a4444f0a254098a65391f4d27e9cb00c2c60a00c12a8c14ea1a441319e9aa9444b7e2824e,0xf30c15df258210c070be6aa5910857940729c44fa895446941af94f2cf6bd88f67bf7ec453b32525fba7f7ec42112ea77c57941113e3050810debca23d094112,0x985493e9882b1d030a0a669c6209c4552582fe99baf400e2a264445045b78b92669f265f33198214d4838a5eb0502e88e24ae891bcd4960505f53105182e59d,0x785741702a054611ce3108c715bc14140a8a2185050ad5e5533c98a60c10420537434c17a65bc4a5816aa942e0a01d638061434e4c140945493ba6bd5bc17e60,0x402ec99259df29c90f6afa95c4a28e8a60188a660894b13bc1aa0132aa32b192b98a28e8849304960b1c6a22825332588c704a81a92cb505c9e62aa231e01855,0x5022154245458fcb1113c28957b29c9b679e6cd4cb09300c]) (by decide+kernel)
def stopd8_10:=stops 40 [0x771232dc028b95c50934b72836a5b90a942dca10996e50224b72930b74050b7281865b941b32dca06a96e3be50b729d8b72960b76450b72928b62830a72800a6,0xb18003477003460fe0068c1de00d583b990034773a345f843560fe0800d1dc00d1549dc61a3b9868fee463f8bb8c2bc5dc015e2ee10bf1770068ee006848ce61,0x1a0c75003478ec0068f1dcc001a3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 546 765 [0xd3f4cce66f344df21212dbca06de8175788087339677e30577c97501cee65b12842c283963e51332c431089e144b1f2879967bf7efdfbf6bda8227dcef3efdcb,0x149122200e2af64445469dbe6d944d932399cccf662159f280727144e7269dbe6d96b9ba24db2049924492cc401c15e2f60a68aa70942b325089d0893549414c,0x1c9e64b3be59327bc725b0cd16a2239889564050813a929492cc514463824b3404f3f60a054c44b30c724a9015ec0a069922490cc5106091cd00a6225993ac85,0xc4a6e4f4365ff2ea5dcc431235c9132c1408881154d60bbe58284231c1518a3112c1351885501c9650519773c59a0c7100c9653534f1880440a54d4853cb0933,0x55676b32c49108622de6aa1b806215534675573310c47a4a20d95d16e6a18bb3b79aa96fa8098082501368842b2bf120c44b11085890239223cb6895f05826a9,0x150b4cf2662204abddb932c119678b31088bec46d0996e981440c9afcefe622fb1166482d082a3e1ec4924d6677332c799605108a096149]) (by decide+kernel)
def stopd8_11:=stops 40 [0x305f9a9460fe346061de00d04f9dd4801a3b801a0893b801a9877200068ee0c30068ee0068c1ddb001a3b801a14f3b832c01a3b801a0a339870034730e0068ee,0x7dda2bfa5a2fc98ed17a4c2209f08f104f847882fce9c415e36e20bf165345f3938fe29a68bf4851fcd6e2fea1a2edc947fac68bf3d9305f8ce8fe33a68bf19d,0x22d1fc27768bf0bfb45fe4b457e4b45f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 616 722 [0x9a0dc1042869d2032cc0677833ac17cc339ce88605a9829c0c13286060780331c40325924cd38b420338c8f878724a7266926f996065980337c088453816a4b0,0xc1b94e05bb84463894605b9843030cd1889619f600c0c2f05b78418e4bd35033dc080679aa4c9218560b6b137480606139430337c19b6032fc194e02d5c43327,0x9a6b01c6703ee886067f8326c12cc42899113d4437e1f100ce7088655186241fd4dd259ccf237e23381a2104fd21bd467102e1c09538215511a17067443033f,0x2edc81408105dd810cfb200cf702a4e42ead1817660d0b3a28a4e4341dbf931c86798340c18de0ba71ac554417660492e45209c0327c2618907c2e3ceda37e2,0x5027fe30348caa20347c2049e2440bd142fb7937cb067a4b1dcbd0be7868daa068b8344c068780d00c0fd4f4b7ab889605e3a969484229691118e0a100605dd8,0x761034adcf0d4b1a0fb181a8e0d27085e080f82af181a863d48d10d3f1ee1a7620cf551d281a80e6938481a6e0d3316f0d1f540d2f2381a5642b0d27086fc07f,0xfd1d22ba821abe31c4138210689aa0fa28420446ba06ada7490d5706a991ee0697910e1a1e09c678ec353deaa880d525481b943ca04271114f04d1df3d41a81a,0x92548903034cc02f29e7a6826e67f9c431d8310068f92040868baa53c479]) (by decide+kernel)
def stopd8_12:=stops 40 [0x417f9064caf0fb1932bc64e017e0040c89dc0040c89fd90644afe83225f8c98c897a90e20bf729105794b882fc41d697e4c60041dc4c790af263805f801168ee,0x105ff4985fa0e85ff44892ffa15597fd2517dd0615fd0015dd0017dd0015e13a16e55620bfe80041ddd3215e1f7d0afe900b71931857801932bc00c9883b8ebc,0x7dc02bc784417e4ca20af3820bb171]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 612 856 [0x531dc6205fe419ea0e49251460a65f928a2a84e98305145e14fdfc56ee210cfcc02513d14d2bacf28942889270997dc97ac86e526626473049e62b937dc83efd,0x6e08d440a266132533271a88a2f042b20591578c2b99ea12101502046372205e8a1798cc980c906092c772f3199f4831083dbab1c0a8e3b108553d03eae204c,0x261a8f4428cb50688a7a80d4500c42f0a7da65f2ee0844052145baa4aea2e19221504988f304933e06982898fece1720fbf6a4bc03101f10af042154134c80a5,0x1ba809d39dd30a4a121700c29eaa881314c0f33090407c1bf4230e92d414e9c2d3419a108e5a94e8f4761a53a28817a9ea0352861b2dd01a08267a49985ca028,0x816ffcf2d4f6140d10237f5342977f6309311ae0ade2108e0510c57926a30d342b2e772aa203e8d0d3402539e8ec34a746a617d85552dc7dd3fbf63b10c4088e,0x6be20adfe7e695f114f1f09e73d53c7ea57c0f1dfb182229067a657208ef1045e0ae64535049647e325e13fa0b9a1ca1154ba6529fe3b222c6a7d8060bfa]) (by decide+kernel)
def stopd8_13:=stops 40 [0x185780805700805f00805780805fa46c02fc786017e4cb00af265805fb95c02bce402ec5c6017e91700bf002201dc004403f84ee017e17f00bfc900afc900bf,0x107787d88307787dec107787d89d95e1f635a5785f87d95e1f668257c05c5fb6805f844c02fe04c2fd0402fc30e017e2ff00bf17b805fc02c5fa6805fca805f4,0x1b9105ed20fb107787d889877a00fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 811 903 [0x3e0a3114f14a7df9a6188f514f8c12d3d71df3f43bd5477d0e4428082414f2d347f4513f4025a72f7e5cfe50210162a94f2988e57cbec62a727d806229e2efcd,0x2fe82dfe7e53d85036a2f4b788eee2199449694f508fa948ed5fbf96ff4502353dd3a2bb97449162987b301439afcc8f84f84ea4a74f69995495f2fa54335122,0x889a3fa200c4a7f98ca0a705e091fa94ea988fe886223e229e2effd1af882b7f9f9a57c453c7cc79cf52e3f52be078efde7172fe7fdfa417ec8862bc5974fba8,0x45772ea7247c9e0d4a70d8257cbe806223e43acd27bfc7a23e8ac24a70aee175090a7c60fa239b527f5118f108f18844f5fd11a8efa848ef282c111ce7f3d477,0xf50b0a7a5fd1c77cfca700cf48fa27e35f111ca484f040f1dfb529e3e7ba9ed7bf63498d33b4e9f53239fa5af96a47c97aa4fbf3513f48a0b05b59f549927ba7,0x78a5785a69f396a09e8223cfcf71dabf7f1588fb1c890a331e218aa23bb88a47ea2a9bf81a01884218aa3b7700ca4c47a0bca7d414df47e7077ad06762946188,0x1c1423dc030514b750508a5b298e0a8c423a31f1833f11c3c8310f7e3becb2084840aa73ea0a0f477fc03108e231e2188f4bb2481275401884727e6a108d777b,0x8daa5462051e8298221d1041341936c905a54881231c04435e2351947a18e09b6482b451a539bac70754f519d0f3cd28241e826e229c43b5c8201c36d288b653,0x2352936a92599f5d98]) (by decide+kernel)
def stopd8_14:=stops 40 [0xd2c820efc82261de832083bf2083077ecc820ef519c820efc81841d79040ae9db9040ae9de3739041da3739041df906b4af0bfc857a8c882fc40ae97a20574bf,0xf8837d254417e802fc41be17e20c1fe17e0041dc0041a09dc17e6824fb96882bcec4417e39e20bb493105fd2c857e49857a0c857e43057ecc857b2c85784c857,0x17e13e4f85fd827c2fc615e17e00af0bf085f882212fe905]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 637 950 [0x51ab4c62108f4413865cf6f90510623c268a210a4714829d0310847c42a821af3559259984b0cc451789a842939974a129e8357910c550a02f341a88f49f2d9,0x173cb2cc109f4665ba35b967990e66d22515d234c293e7cd5424d1acc8209c33e680f293d5ea2a88679ebba35e285329abcb0cc109f36667d0ebc8316a5350a2,0x3aa4a14091bb4d4d9644435e235b947a1bb488e0b7f146af2a9c42d1d06e285cfdd283ab48aa33cf5dc8329d0cf09cf5d8c345028c48a71035177f1f48d4e45,0x84e814018aa703269b222714505d4d4a49c1051896f32901ba117012869d6f32aa7aee4f529c9e311cd5e4968041681139469d57d210c5eec92a1824e2846972,0x316ee8e0e0ff9cf280fa504a6cb255ed0e73df9a8c469a266c52542815d228260a15cd864833d258ed08030a093cd08c7d4f415c1d149740511bc486a067a0aa,0x71882835116e09a040b3d152fa80eef28214c9e66b310cc786bc1df51de81c24c15e80b372904744111e88d309c4d00c6fc51ea4e85a89a3d44b9b948815a295,0xc5ad2a8280b50514b]) (by decide+kernel)
def stopd8_15:=stops 40 [0x83fa909d8837d009d8837c4ec4183fd23c417e21264bf13b0020ee6c35a4fa61ad27c60d695e006b4af7311fc0081ad3b84ec6b49f72f1057849882ec8847f,0xe003083ac0083c76801078ef600041dac00083bc008307f8e105b8e105f883c5e883c5fb0105e8010a0ee17d105f88905fbe1057ba105f844c20fe080041dc10,0xc80083b93001077000a310738e0020e71c0041d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 756 974 [0x83d5c6d920810ec0500609508620f53023d10c41e9e042b588902b8898607a3aa7a1e964257553da4d0ae6d924b1d9067ab1c3d1c6c527aaa25ec148a7a0d6ef,0xcf505d1df0440386a06a23d0141ccea6bc53b503d6c8f43879381905bf8a1dc5f0328e01ebe27e03e8a304ee68f442a821af03d5c70f21a082048c7016fc3d6c,0xd4e4e5dfd10c49de810064fd07bd85192f3f69c9f8ed921eeeaa0f737a1ede0f6b53a0f673b87b1b86916699773a72586cbffd8fa1089608ef9333a94f01d1b9,0x6b988e16554a7108f0d9e87bf8db255441efe09c4d00c6fc554401ef600cf4dda50a310ef050bc4229c03049647e325e13fa6bd0887bb80563838433034408df,0xa36d9049647c40bbb28a712062101102223e086bcdb649677da6620f870bc4d424db20e6b52914f136d926d927551540f8300bcd43516b5222236d93859259df,0x3d408b5e2021ec625a9326d921f26659820bb5267d00622589e884a4c9b64c607c9835e241b076a44cfa07756d122eb6595afa86e220f8f08770f8b00fa0a0d7,0xc408b5f1f48671041ed651e668905866089d992dd020f6712d8e6439ad4887cd85742a44cd5207c98436aa204522426a900f9302b88146c0dc43e5c2ba155102,0x29ea5713dea7a83e8c83e7c6d920896a2cccd3529c4786caf94e906bc441ede25a8d333c94ebf304176248fa120c4080303dbd52582114e2102fc]) (by decide+kernel)
def stopd8_16:=stops 40 [0x20ee001841d40041e3b00083c77300020ec600041dc0044c3f9000107f001060fed80041fd480083bc0089877a00020ef0020c1dfb00083bc0581077001058ee,0xd0081877883030efd82061de00404f9dd480083b80080893b80089877200020ee0c30020ee0020c1ddb00083b800a7883b832c0083b800518839870010730e00,0x52c417e20abcbf942261fc825083fa508307f6c9420fea42061de2064c3b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 866 1001 [0x7a18e09afa8f37292a60b4c645719dd77d79b8b474ce6e85fb12576a2a8aa228aa33cf5dc0310a102210cf04f5d11a95e653899116e8abd892337c641f670928,0x82a997c8d444b82091864c6241b8062a82050e22463114f38c910803108d40e6f195413cf40d320c11dde51862a899d06e810aa9e8638200caa102227099af04,0x415ca4a19e7aee14165e4a4790944f939a19e7cc81950f2d72524e4e7d0502881282ca439c64c614e3a454ccfee7af968f45c6c88979e9e73e86a225c4243510,0x49f8b3f599272cf87963ca4af7efd8f4b24b3e8649b9454ca0a8a22d20aee5187e864e4f9c9e7644032ce6ee454a1025e467a2964dca17dfb05882a2a3e1ce66,0xa9ed66be53af62fdc3ebd253f6326acc8291432ca990b798fa3599d84fba94e47c3466404933233c96b5f1ff7eceae57b3dac39f9cc9291141215d36e85a1e9e,0x34c73d78bbb994eb2cb3a370a7b15decfba7052e67b42a8cf3d772820182051442789d3a0d662022d9fdbc8fa53d446a29db4823999db4d45ed4653a2595928b,0x4d1676720a7328a13b8fa1d9496aaa23b792f81353629b4f531613cfb69421cfc0910847a4ecee6679cc2a24400635be7ca3c093b09120148f0240866533148b,0x33c37a94fe1c90620d04f5d154a7efc03114f1a532678d27a33f0660ad7f63228c478d3ed2f12523445c990cc585b3ed24499b4cc27af999572ae201f1250899,0xfc451dcc806089082793220508a7041b81419ea229c76a080623d4787208ea30c4ceaa771281231c154d7823d0c7102b554efa55458e8f0513c018ce94120f6a,0xc60b3be8f442a821af236613868208121546]) (by decide+kernel)
def stopd8_17:=stops 40 [0x8307d99c8fe67260bf51b1fd46cc17e20ad4bf0bd10578a8882fcacc417f4841637d0082c6f883058ff0b5105f958882fc29c415f4930837d026106fa61060ff,0x36106f88dc5fb9b8fe57a3f9a2882fcb0c417e55a20bb7351fdccc7f3ed105f883432ec4185c7fb61060ff1951060ff1056e5f86c882fc3644183fe1082ee10,0x127c7f49d1fcae4417e8042e37d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 644 1070 [0xe73ca0840ffa0899d41259df11de200c1d788f4517309c4d00c6fc5257110aa5b9067a883100b39f535e3bd3a46ccb51e879b273ea5a6fb280583bbc0a4fc07d,0x9ebb84b30f564d0130cc70452b8884419ed4b7541821073a8809c4d1bf118e02807048598ea3d0f564401ddf513a10f3e747a1e748815a97a0e4ba899a3fcd38,0x6ea137e4bb6d67973e59fccfbf05c4ed49751ddbf2398867b36a0b83bb7fcf547b726e1f0588e4b4ed540f83e82be8900cf6e4d6705dea2a9e9f94a107b726b3,0xff156047317b7241857447a08803feb2473453c13d35e7fed4a3f590496654efae8e1e2ddcd3fd2439a95650a35154a7806082e12669a262a66e433819c1ce76,0xd02147a72091327d724b9782f259d749bea3d3943b3540608389e9ccbc4054b1111c5e3f39a64fe9e1f8e1f3cd442180e2ea73d131ff10f358bf9e4aee73d131,0xf6e4c70457883ec1c2998b35d6b0f39a3a7626bc4e78b135e2a94f3d744094fba415ece7885e09f64f61263a358a9628768129cf3eb9f60304831082106e086b,0x3f292798ac963b20cf5082999447e328c30a662fce4108c72deae09a37a90d30f6e4115e8401cc74298237a91130]) (by decide+kernel)
def stopd8_18:=stops 40 [0xfd28c7f229105f883492ec428e97ee863fba08fe57620bf2d7105f0b2882f9cfc7f73d1fe9085c6fd26c20df347105f96a882ec874417ee763fb9c8fe29a20bf,0x847400ff080051fa101003f4202007fb20800fe0cb085f840c5d840c5f843c5e84605e8438a0f708e941ee105283d4202507a8404a0f7080141cc27220bb7451,0xe002fc21c007fba005f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 702 1086 [0xae2b258ec833d551de231c568c310c615406088628c1042f3447b520b92e5f511ed4823452a84e02df82f259afc9bea3da943b350276a23582c768f442a821af,0xc1449a0fc644f766a3b288c7501820e27b924b409ee484e268df881231c0441258ec030554762289003a3db955113ccfd643446331c1bf551de8573db93d25d0,0x2bf4169260182eaa2670d341a0ae24bc113102a82e0a05e29dd03aa751595020710c54d16c0aae8144f414f7d8af67653529e5827bb24b31d1f8c892c7612f31,0x46e52811eeda881788efa362902c67b443881c7a9611f0d414f12bf15da239ebbe2082be40ace085cb3859a89055628e79df3cc9042ba40b504afcb6cb5e5482,0x11f29329c57ed0060aa81e4e0a288587a94fb92512fdb6a3eade5aacbdf3d00c96219e2c886039ce1bc97510aa0c6210befd4448f20396d42cf02452fbe8d924,0x74afb3db184e20d88d2ec9476b2209c8c94981b8842b2bf1040fce8a784e318ada57db6f056025610c447c31e1a223fc982e08afca281827b0f0a0e2c18c296d,0xa88f41408e1e2c8f81af20a37bf447cd4c141a2538433b784b3dfd02154411f4a9fec3a]) (by decide+kernel)
def stopd8_19:=stops 40 [0xef0802c1dc100163b99040077044c00ee080053cef0cb0800ef00f0af0801e1de1070039c2000c75840018ef0810e00eb0800f1da1001e3bc2300076846000ef,0x57840ab00778401a8ef0813200ef3800af087001de1000449de1004c3bd0040077840c30077840015277ba0057847400ef080051da1000a3bc2020076840400,0x23a007f040028fc080051fc101003f0202007f009057840120ef0970]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1374 1116 [0x9116f13f6218865d4f43620018c0b12780619120540cf48962447975e1eed0a044c82ea497ffb34e588111e88a9128c88f2ebed30c426c427424bfc965012b14,0x4965424202c67a749da538a8f8211209965d47fb42cb513c537e495f29e58800632401868c8159c19e14095907daf71850450377b4cbc4ea21084618ce206f6,0xa041cd2057419e89da40baf028fb12814d20f8ce173eca796085138488f2dbf748b282f74e113ec4030db902a067c3fbb49e914b54e1b1205402bd8205509b9,0xffc92799bcd15f04598bf3679cb15ee53d80318592ca6c398cc423c376ff8904567a3cb7ec168192c125374d4ed2be1ccd0a73012b16fda96b9c876705dff394,0xa44fd020314ccc6697313e6d330408a8ff4a010d8365fe00a58031035100296a824ba9e98623c508f6a4b10861a7ce0833c47fb1165a825acd41c6a4014b14f4,0x6229fd286cbfd08410f62c41644f633d7b2929f4f6043602a3c7d9eb49e88021b14161b2ff964b108a0101909028a8f4a809e2d5fe21b0484a202da8aee55525,0x70cc29d1eddcdaaf9dcd366b33759d391f377f647d08e13d54022754aa105f0d956380318b53d4539562685eacc032be9cce41112cf436ad8a3354e5aee52d98,0xb7cdee72f3108f8502882d391ced2814bfece658caaa44529f53a8228aa4bff6590d116a7a094e15db49753d2ff02fb770278044e11f6057712a2682599acc16,0xad264104a73d07998a879db3f337326618f33607823cc719cf4b400632c710419adcff66ad8c45fe7a8b66f5f6d0cc1dc04ac5b121210e6a73059ff30435f5d9,0x2209dbe97f92d066bb300c479d3ce13c48f1100613cda259e825b011300a120c47ab7d2ff3bf911e091b57b4436014da310574cc711410fe6a33480e5904cec,0x3da8044e74018c8962283342c81905e8235f1d674f18eb3db1f47d44873027d448052d185012b0224ba9ed440d4552d8846386d9c9753d0d87a050018c638ebd,0x5569fcc09e2144b3d06a22be022654e028147749e8089c27a33a174e2108e1bb4419accc1694293d446b36cce952b70950339f994f354eabe6cf873b48fa284f,0x6c7a0ff896895327a29987a01880323738a04b4100436010288a667a5a9e88eaa63884154021b1e820188014b73a0487304457ea2027823d112c2c622d4f514e,0x3505b02b3548f92f0d05c8fa57895135510811244c0d447c4af0b506a225f523e8297e14532d8aea229e24088297e14111f105f40b196c34c0a66077c88a2008,0x80acc0f5040b5044019584af]) (by decide+kernel)
def stopd8_20:=stops 40 [0x2000c77040870075040078ec0800f1dc118003b02300077040120fe0970800fe080201fc70017c10e003f8200987f200800fe08002a4fe080020cfe0dd0800fe,0x2003b82061803b82000a93b82000833b83742003b823a0077040028ec080051dc101003b02020077040029e770658400770078570400f0ee083801cc100063a8,0x102ac01dc1006a3b8204c803b820080771c0057043800ee0800224ee080261dc80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 1157 1238 [0xc5ce277cbfc0300cfd19cf044af1028738ae301c415bdf81a5aa42624ad0aa9df057941040151843173a0a2200a8c080e6979c1d1df3d25c66cb20502fcb62b1,0xa77c04ef9e8060135a310016e39e0af0bce1bd08408285318817447c453c4af363142923e77e84212852208b447c44b050fdf88072fc0d05ea73c1020b60aa77,0xf0545f60940da2ff3da2588a4497d80177828a930a03ee02dfe17dca602de11e238f514092da005de0a09e94519ec5ec01f70aff1450a14d80b790304e70de0a,0x138672fbf719eca7289b3bfc2999bf68967b1f7ed15f29c05bdec962bb25f60061e0a8a17db267b45367b3016f08f10c71a8a9c959c00c3c7bf60a0b619cc016,0x97b3cf980b79142fbf7ce2a581298a68accc552ff0ddbf64b19192fba9efdfbf6bd9efd94e02def68967b3dfb41405bcbc4ba67b024317d9ee9c278b8c97d801,0x53d0d97f96ccf4a086cbfd13f0a473a8046e12fb113e6202de28fb401f584a6a7b9db02531ec49682af60046e17cfec2fbec4052c50ce604a6459b1cd15f0859,0x17ecf42d386c57f94f692890089c917d895934abe4b3419b8ce8e74e6bccd97dbba48a40227245f6146a0fb3d0280a56d7e7233a7a9fb3029b28247bfe50052c,0x7dc4c1652ff2805a6421cd266056624668b199cf336d2724098937ec4da52afa4cd967273c59a45f68a573a708c9bffd88f0c74141f610cc4446c1ced6627acc,0xcc21a5db4b09455ed7152511bf7e941600bde0072c63aa96a2896a01559d2531bfea26cddc7dbdcfd01cb51cd2c39dbf337423a6ff0bed153d940bdda01698a1,0xb11e218e817bb4034b229e80536bfea32cddd1e082e959cbcef660536376769132038647939209436014d8b515fe504d42d41403695003c63d3d9a39eddbcd6b,0x9292260497f94f4b511b286cf6ff280958280318a0125b1d081631ef92da007260166b36d996ff00c033f007b6859f38125b0e7c73232504fcdfe04f114f4365,0x8b4011384f42d21995ccf669b329c422ff0d88d7ed676f3db991d212b2a9d1472ce5d4da509e080296f617d2ff9f88638d47da4ace007ae589aecd0ad9a73f39,0xf3aacf9fbe7326a69d15f2ee63480958594902429c365fe57cbe9ed0044e85e4e4cb661efd9cb324e49a92d394f258c97d263485f68563920f9f402270a0a8ae,0x4021b023d9e3fae330d97f80296284f19caf9e91cca7297f86ca13ca7a5394670d97f95f28a321b91127e8ee6c]) (by decide+kernel)
def stopd8_21:=stops 40 [0x79c1857843830ef0811230ef083261de8020c3bc20618c3bc20548c3bdd0c2bc23a1877841430ed082861de1010c3b42021877840032e77040120ee0970800ee,0x4947f04941527f047528fe092851f81250a3f8202947e040528fe3928bf7528bf092851fa1014a3f46482bc20c907784b8c2bc20558c3bc20cd47784099187,0x2024c7e840498ff0839a5f849520fe3928be087251fc1254c3f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 811 1263 [0x80a858559c0043605d2cd01018018c2402deea88f45a9c800d5c2d5fe21b0484583c2015eb5a856bcee2de616ef2a804d642a76f4080c29e614a70a1d8141b14,0xb558039b2169b0b3b8164b082c2e1613010d8057bc8f115b30ac9855bc2ac600c8c2a7ee7021b0a7b852ac287e0507c547af44010d805becff88b518552ff0d,0x268caf96aa94f1f423c27d48fd41108765b117135b8e00c6170f54f515f170b1aaf529eda067b1b305c1c6c17035fe2dfe5ea40031845bac2dc6160b6b8416af,0x638200958f4140031b1c355ea1bb62278062518682e6eaf82e26154a78f8860b89803115f17331b529c05cbc2e56172708223e2022e46171f00b8d8b685c5c2e,0x174300958f4052c8c31543618e6a17a02e7e4638af0478b9dadf49620092dce5fec1880310223d1035040f56a00a6caf2ff05cec63826a30c48409e86c3c11e,0xc4aa200c46188175302174f54f42795f05d2cedaaa2457c050200c6749e247c51e821af8843b0d1279ed7c416a29e3e85d1c13cf6a2048116bb529e3e8f8c1,0x218836c19e8d44539062a8208401881a9694ee188175300b97803230baf847a0ff8969e8ba3845cac0d4021b02019195aa3045d6c3a2e4e175707a0800a5963a,0x351b02b30ad5c102094e47d0af117730bb38045d9c2538062bc176f541112f0477176b0bb38a723f5111f017670060bb18114e856ae08817a20b514e818811a,0x177b0afedfb6a4fc5505ddc8104018ef8cb50062404368c123e7a5a53c623d123e4b56d3a05dd01137539c5432d5df117f888a8dff182afb4110380623d15bcf,0x2f161de331e85e1c03f8a1783038aa2fe877a2d177f554beda8bfe3f3c7ff4]) (by decide+kernel)
def stopd8_22:=stops 40 [0x101163fc209297e14e10af64f8af0827a5b840932fd91c2fd93a2fd904147eb20808fd0974c4f844da8df3898bf087131fe8022637dd262fc23a4c7f844c28fd,0x9f3960bf7560bf096051fa101583f4205e95e10544b70839e5f84d458df0813258df3858bf0870b1fe10224b1be8021637dd162fc23a2c7f841458fd0808b1fa,0x7c1fc27c2fc3dc7f6810b7b120]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 822 1173 [0x2eee121de20bab7efebd10d53c489fbbfd400c381042f26b7d29af38691408bc982a8102f1e160bfab5bf1085657e2849c04acff83957f6fcfc04ac418877d41,0x7a0842103389358511f17a75440bc10933840891f17a32a891ac40bc55003cc2f3e8c1a824c615c42f3610bc585e5c28420443bc03050b358eaf6d408ebfd416,0x40e22f56100bd3ad42f467712016f1e82050034e2580891c445e0a8c12771e92d1acf417d400f31e4480bcf963889398111f17af4623d0b449bc080f17ab2574,0xc45f1c0e2506017c3023bcb45efd552fb6a0e39cf17bb0b7cde2f6e127f08aff6d47fd02fa82f66047783196d47fc49ec0839e0a2be7a8592c57a02f5e404f87,0xd7d417db5a252611e86f110bedaa2c7040beb858251e1bead6fc421595f8a127140e25165fdff1009590897821287080411de0a358eea5e0845f4c2f9e17cb37,0x53839f1968877a05e0353d05f7ceda08951a313bc471d5eda811dbe253e8c17b30281623bd5bf7f42a5e23a225364ff89de8018746094b954f75e842bd400c38,0x70a331e41885f9c47d084007990ac5f8cad46f5e80bf99063e1d23c45fbd182fd6b45f9cee019e95f9602de1002d60de80bf42fc612ab085210848182897c609,0xba17b70bbd85d8c0b85ada1577099d84acd0f325abb50bfb8033d1797098f00c42fe623e221001e60b54626742fde03c4310ab2bfa9e8a06217eb11f50c117f,0x30303e181b1d74aa9e2cd44ac605c5a2af6133f2b9cf0594f52d5a10007b9dd7388e08ed4b1a8aa2b03fe8c098180f2a94f180b0c038600c2ffe017312c05fec,0xc17ada15630560408bdd81fc170f5b4256e859807b95e3120a051d029ded8fff00f70c0b958c1381fc182]) (by decide+kernel)
def stopd8_23:=stops 40 [0xe844808fd080971fed82023fc202907f840ab047f8405c0ef7c08af08f811de11f023fc2020893f5004047e84042fe7e84041527e86e84047e840428f98c10bf,0x425c2023f42055823f42022d93f4202e076be0456847c08ed08f811fa1010849fb182023f42021ab3f417c2f4202f87e87b822f43dc2023f5a04047a84041a67,0x99c7f0938b7080971fad82023f42021973f41482f4202907e84b822f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 1226 1375 [0xe2900d0c0302ea88a5f8add1140e90093853b184308307e47183b2bc0305d9c2e26291f258c820183702bafc57a03066112f3f402d605515a00ff7a4b1028aa2,0x10c1585630be185b052da95412f8c4218845b42b18571682008193b40c2991c1a8068e420f53d17fb08a484ab82ee28576a184f02c8f8c258470040c3b18470b,0x9e86d080b9805ffc0a9c5751f57cbc422ad85f84e08606cadd401731ac518803061ec030ee15aad90e30e6186f0c35a30619cb5892e9d8830c647481d54035b2,0x7e78c11aa7a8af8c018d57a94f6c551008c318f78307ea7a8223de2388bcb6019f0c92f3d3623a176c430fe4007f600c185300c2383750460ed68093a7e303ea,0x503f1ea73c1fdff0f180f08a38197ada8df071e78c13bd6f9bc602c55fcb5583fe2285a3e3d06bafe2bb4c7107f4bf93f180700e63ea47ea08843b2d88c21adc,0xe12cfa0624d2f0402ff3a311e128f883116870621c08118830ac17c3167286cbb6a01d0bd0c39aa0a1088c17a7e1e30268c1c7b78862110f501f1e30de15db0f,0xa18062dd510ad18bf15ba3166062bcaa218ab0c538628c313e2fca7c60c4d81742f8e17830bb5817175b42b3e24a4b194324a7abb49788430b298c4ae32d4312,0x464118df0884112b56a18db5b154d60b1fc55b8c6bad9ef18d34fe319e062dc07c45f2c0fe0b8dad8584a172aed18cb02c8f8c638630c0fe317e18bb08621c01,0x3ed6d031ee003dcac17cf03f82e3eb68af942a403dcac620c0a075a053bdb1ffe01ee18b72b18f303f831de063ac31ce00e8caa01a380638c0c5b8189b02b4e2,0xac324e5ac648ca5d0c8f900ab8646c8645c8e3226154035b0231ee18e32b07190f0c8581dc641c320605f4c2f0e17230ad58ae9a89086201a96c5631fe40cbc6,0x90bc447c25f4e5a0188123e32ae29c978218e72b608bf578cbc54e219530ca7844188110ca58651c0ca19dea2b4829f0e327e193b0c9b864cc0c6f93b8c97864,0x2da18a30c21a32be5aaa53c7d4608d436322e3de0c1f845e47ca70978c498d832d619670cb19dd47c432be195b5381fd842322618eb3b8317646c2fc189f0c1d,0x32c62fcc780cc18033b2b4056bc3b510cbf87743bea63d0c8f807f5fc5632f64314ec78c431f104bc1114e53d5b6c19770cb9865bc2088f8808c8d863bc0317e,0xc619beef18ab03a172b0ad98ac9049dc05218df0ccb958ef45b8ecf788664c0331e401e643316158a15701d62f16172715b20196a4ef8f8cc3846b065fc865bc,0x2d0ac668cee007990ef0654dac588a17f708b978ab91de37c625c81621de08ac667dac43bc50ccd856b4ee2c19770cb990cb591c659c08065e0653c324618f30,0x18327e4231f618db07a18b3039062019bf02f188664c17e2337619b70cd987710cd7aa63c64ec2b19ab201fc3d0c5786310ccd85198f00c4334e23e8d685f8c,0x3592e3b259a257edffa350674c8673c0024e02740d7e08672c0c1b85c176f0b99856ec4849552958ce3aa0ce18b44d617e]) (by decide+kernel)
def stopd8_24:=stops 40 [0x45e93384147e849c28f50844628fd0824228fd082b81def8515e11f0a3bc20a987e840c3147e8417b147e84141067eba145e847428fd1a5085f8ab8fe1055cbf,0x6c1051fa1050cb9fa105483f425c20a3f420558a3f420a2d93f420ae076be1456847c28ed08f851fa10d2c51fa34a1051fa1147c51fa2ae28bd082ae28fd2671,0x8f9d1deea017e71d17e8023a3f4375d17a76610bf0818a5f8414b8fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 753 1391 [0x958c78c2d64d1200cafdbf101d638ced8831210a6a055f96f0672caed0c7402d6401a78b78a028aa231c55101692689037f5f882b1c675d188409c832bf29baf,0x63c60cf580676c8183b46538219d754f449ca740ce79db4278c2aa96fa884638ad9c14e1834188500eb1c67ad1850457f6833ce160cf184677c47cd09dd00f80,0x1a033a219ff2067ec0c1b85ebf105e05a489862401ee012b05bc0442704067dc33e6447c67bc8188b598c342d100c184300622be33a636a538aa8307e0a72714,0x67eceda6b25c763ff1461b965280fdbc41a1b038342e1647c684c20ac71a0f240e02bbe340f96f2bfb6a0d0590d0380049c04e20a05dcc2e6e15db13d259ca1,0x230223f51541a1f00d078270681d4e3076b508551223e818af70c10c744f50579c0196f1a0c428c78c2c64d1200cafdbf105638d0f848102704578c6a055f96f,0xe08c7c68ac08344e0109cc797f542bd6a9688d1387504e8198e47c4309ca729e80d012b0b1e0189461a0d05abe0c2185529e3e281ffa23f5060fd4e4e02d201a,0x1a3f0860d1daa2bb457cd5050be7abc02970223a5620d4029700958421880543150608d17874c331c68dc47c271000f315f8d19804ac345e1d44f5057bd5121d,0x434c61a5f2bc111edf457fdcfaf1071a5b541552d34695c80447034a6068ecac57ec4ecfa28c7115f8349e0400b595e256892c57dc6bc4692c0d238d1a43096f,0x13a012707a67047b510024e57a6741b57056cfc581c2b1c1c1a6f01b511e96f003dcee2b1c1d03188afea08d1f84238052e0580c6da8f4afc69ac34ce]) (by decide+kernel)
def stopd8_25:=stops 40 [0x5c5fb6745fbad45f84cba2fd03a2f43147f08e971fed823a3fdd0cb97eea417e11d483fc25dd17e156e8bf08156e8ff745b25fbae0578475c0ef7ce8af7ce8bf,0xc20e417e1561065f841f02bdf04195ef820cbf381065f85484197a57e109f0f9084f87c842fceec215e10564bf083325f9db842bc375f15e1082cbf0dd385fba,0x702a4bf0815330fd4a5085f841132f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 944 1680 [0x3826a30c48409e86c3c40731c1004ac7a0a39f8e1aaf50ddb4234ee408af0697c34e63598024e09c400d98a43a0b6220c484139e9ba835115f8aa01958349ea2,0x18e57e281c9c490d9c77fc40256103c69ec851e8231c19d0e9140a0b5bf1a6708518349e04abf4152ff8f517b8e024e4240e4fd0e98d021386d5f68eddc698c6,0xf827a20404ac024f3f01130802b35407c70aa2701d638af5602567fea73f1c0acd1a04c71a7f01eafb45657e23bb8ab4122c34d6048de0828b10c9055adf8df1,0x52eb780622bf40c5510df8d4982da881a8f0d4581c508d438030d12bf058d41958fb5f93925749892e748065a235061584ec80958af973e4183c2382cd00a5cd,0xb7a00d0c80695c57e07ed4264bf750d4f81647c6a6c201a19d11bf154115a153dffa20351e108354331c406a2c22bfaa10aa1a3510861a22bf1bf4804ac20683,0x3e0467034b63fe68448638bd4021195a0a007050ec1096081a9b7a12f2bf12025dc016f04b046a9c00e58106a8c5f90324e223802061d8d51813da806868c2fc,0x2419682357e04770256824f38802d6100a8c12c45e86aede92f379ab005bc12c6adc0d5986abc019e8273c1628f6a015786aac22b05d05935d420049c0828435,0x5357fe80d6b84f70deaa2435a64099cd5881482f5541ac30359e106b2c7a2ac39e805ac352d350d638404772d61acc40e5ba915fa284131cf406b0d3f402d656,0x4bf3199eaf7106b2c8e3b1adf0d57846fda822012701380546100e6fae83a00abc8afc4064106b4c2c6b1c357e1abb11f340fda0eaa5a6a11adb09ad58d5581a,0x6f10aa007b8ff96e655c10ab4112c2df40243784e206adc2c39d0a56ba6389064fc06b0c9086384e0d5992ffe9e835ae00b70359ee79b53d1aa707f3a1ae354b,0x456239f93519fbf101ae708b7801eeb504f519cfd904ac131d5d9c6331c400b5843381fd22b882008193b40d7591c07481ae75403470806b6c0abfb44e78b111,0x1a396b828101c0]) (by decide+kernel)
def stopd8_26:=stops 40 [0x5397e108c4bf382fe5f9f8842fd4847f08a425fba48fe10b0cb70855a5f9c17b2fcfbc217e11d1cbf3ed085b843432fc2054f03bdf05495e11f0549de15300bf,0x7e8022e37d036086f9348fe3f63f841fb2fd004906fa0081566fa009c0ef40f8af4011f1de12a17e80e17e10294be0844e5f040c3e077847c186779c0c32fc22,0x1f4c2bc23e98779c985f844a92fc20fe9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 845 1431 [0x6f0082a8ac1462097aa91f1120447a206a081ead423abcbfc5460c298029b0d75844e28c7a88f44168014d809c36afb4630a9de7e5a84701030ed5fbf83bfb6f,0xfba588060a145f853cafc4615cac016f04b041178f5480958457e8196c25e47ea4b10277e2c50b7f4edd0425f0182210aa2005bc23d5506a2670503510e8ac01,0x7f48ee9a082710c295551338281a8ac40986205c502f10843108342d40c110816038065634016f4b11021ce019589623500b796bd00e0b00a8c4b343d079c501,0xa84239e00938832da808be740617c2805bc8afc5e8873e7fdf406d652c4018829e05162bf185b5a0271825a053060806242002dc8408413c62b98f006bc2c10b,0x7681b0b09cf8c1aff006b61158ba78d83aa7a35ee06c0c28041a8715f801fe059bc0ad56fefc1aff001fe1afb54435ee551239e088e2b059acad435e61aef00f,0x82ce635e0d44bd01b1b231c578038d31adf4ef8847e72ff10024b460d8580618c4e0af406c5c8012721dabc09c697d6fa4b012b08092c018236261b0f1ad4b8a,0xa2c35ee04afc619c85cfc69ca4200dac219688d8d86c5c00b592b459edce095febc7d400b5810434d6b50b3b8d79e8024e1f44009392016b02bc31c699c0dbe,0x9c20061c83780a1b0f54eff1e03516578c3786bbc019f86a21b2b0d938108e788bfafc10c359dcc746b4a5a1d802d61b230aa57fe8009391cf402d64a18363e0,0xb4586737f3450846b96f6758e00938143382d0ee75710049c0196f06cbc218ac1716830b1d0d958e78030e43626a9dfe3c06a3caf18730d798033f022bc7106c,0x2a1b00c0103089c518e08030410801272016b1b6714291cf10588e0]) (by decide+kernel)
def stopd8_27:=stops 40 [0x92fce702bc21ce077be3857be385f847c70ef085825f8f2842fc2044ae37c2044c837c2044f03bc23e0893bce04497e3a23f841d12fcc9c7f083ae5f84e130ef,0x85825f8f29c2fce25b97e71d34bf38e965f9c3072fce1da97e52270bf383c65f8438b8ff6c10e1fe7065cbf3920bf087241fe12e70bf0ab385f840ab387f9c2d,0xf0842fc994215e71717ed8e17e70ef4bf3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 889 1740 [0x48995fa040244ae460a900cb437af6905a0226a8222d12a95af4511bd2762a58905f431e57e8af97712991f4146b102fa8957e23d02d442bb4154550d8639a0a,0xfa95400798412b915442041089cfd031881c2704b26a2a9eabed01078c1024c04ac7a02960631138903906234ea7a1688431326050b554c7aafcb390de202914,0x85fa87a7108470dda2f11647cf69ed8c282284223e4bc0304472fed8064bca85c7cbf13d1200fec0208965a2a71d005ad1895c80a4024bb45082c10a0200b58b,0xc78b19f83a3bd02fa88a75506daf80a079eee3c48f8a3d0435f108761a38f3daf882d453c7d14c79ed4409022d76a53c7cf74e2814774591f29d01fd84f46705,0x94c245c2923517a0c3947fc1137fb78ef5e926c98065e10453094ff89de29df1f297e019d8120c473cb44c253a8a0b8b54c74e7a1017c7fb696fdfd06bafe0bd,0xd3dfba27b4014b8030a20b282e5543311c4ca4db517e867e098622fd439508bbaffd41463ea2291f117bb400f32778197837a13a73c5e019797b6bbc11dbe90a,0x2018aa47fbf76a21548f892cc77684bc03dcb5c148074035e003dc4988e9bc88165efc00f705756662bb503a802af0513598c34423da00d7816850845bc449a6,0xfcb7efe811c3c1012608d752982d08ee85b785dfd3bc2a121239e27128142082bbc985ab7f1020262cbf39e6fe5bc4764c4e253a828b1e205ca3c988f682a820,0x2059ea016b463bc413991544002d605a8f8202089e967e85384b162385fa9ff7e811c3dc310b105fa37fe78ee3dffe]) (by decide+kernel)
def stopd8_28:=stops 40 [0xfb515e11f6a3bc23a797e1067cb708132b8df099904f84099906f84099e077847c132779128fe10894bf4b91fc2c4216f02417e15700bf81c0af7d00af7d00bf,0x907784bbe2bc2055be3bc23e7533bd48c23e3bc20e7c73847c4d677847cea277a59847c77a91842fc213597e1176a37db04d46f8491a8df08157a8df09c351de,0x70905784e120ef097e057855f02bc2055f03bdf482bc23e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 797 1774 [0xde9be8fce23bc4101af0095a7eaa4fc03118f10ef8c14bfebfa89f8d7c4473cc782078efda94f1f12893f057a0a705e2391fa94e1b11fda8843111f114f12bfd,0x4444804446f56a288de93b125a01c715801e6f5140a20500b709408cc85c444af428217d27305c4f7937a472509c4c4d28484ad4804ac3bd39905d4f44739f51,0x44fe6a243fe8b18853a9e8016e2be326eda22188a24016ea8853a9ea29d9356c6011984c7a8285de24522a2c9406f10016e42dde231c5769bd0d42a0a20884f2,0xe02d612e782a820842005ac805e5a0955515a3188a0bc962bd3e904a311301132a626383188403ad247316c8ef1a9e8093810dfac05026298089877d4f464ddb,0xc6bc970182210aa2423cd0a28e6d8c9647c156cb1084220c07123ec18a30573c016b20b527d3ce810bc1a9ecfc04e31de208973c10208f632d4080312060aa84,0x37429d5485984f773e59abc28e4db9100366962c4126690524a051825391f412f00cb507a20c41ed08270d97e24b3d7746c27006cc3b413ab99c617e6c96805b,0xa7aa3317947351460804362d09ca011980a051493828474855401271ed4420800b7028c408400b5816af259ebff5005ac081057d49fd41400b584177c462608f,0x426051480646280af41ff12d3d4d9894520d4021b02019195a0aa8251d28a4f7112014b08804fc223d040052cb1c4c3103a6051c804362889c7d11cf01130d]) (by decide+kernel)
def stopd8_29:=stops 40 [0x72bc225d97e10cacbd086525e8e08fe32f209f083825f84bb627c40c7f2c5085784b845c6f84bb6086f841032fc25c2ac9f0896a5fbab842fc23aa97e32fc0af,0xf17d00a0eed02fa5f927a82fc9b41283f49b40283bb413697e77e3f843bf2fdd647f085b65b841392fcb247f085925fa588fe45210b7086925f841975c6f842c,0xd00141dc2fa28bd75b1fc5f4615e2fa00a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 803 1788 [0x500cec1393689fca750e05908e06f01c07217ae2418b9e6289d977f4142a88f340b047a211e32d48182210b25f188f6a20431f3be5a0e88420700c027e43b12a,0x9883967689372ee00b78258208200b5800b708bf1601358477c1c0f4fc7bf504400b59088de0016ea88bf4013586a25ac41c070b1bfb0a65f9cf04f6a0806083,0xdff905106310e60281a8ef4213e9056a7621c1308989142382600c40a38133201e6d68b4a4d22a30947a0807985073c143b3d42c963512f41166825f0e81fdbd,0x8463789ad0a4ec57b8810873f431e57e8707cee27b27a081409081473d1d00eb7fd2698c24778850b8ce598225e5dc0706c8d63ea043796a071c0b0e0bbd06a0,0xe0a5df2588ba82bd03f9a0c7c3ac7f6f66018838676a2525dc400b7852d0e0d840bc10aa23d102f504afc5768237881c0307af7140920cd02384e5627920bd43,0xea8ec96385e0146f408207fcf678f2424016f54379ea1544ff828764b100e158448c8a0422f0bf24a4016f085084240c148408160223be73c0708caf0106c08d,0x16f417f1823866551d8077e0546009f9002de40e07a7e09df3d1002e6118e00b7a310ec96088804fc22a88c7005bc0918621081412f4474db18846f1647c802d,0x358a035c30de3d24b70c36388640c40aa1a08e2195440e0085870fd18386e10845bc0fa20c1c3b1062b5510cf1c3f003961c3b17f8e1989718040e140a4386e1,0x2304711d511e1b29c9638861c332042b03450ac0d]) (by decide+kernel)
def stopd8_30:=stops 40 [0x1dc09494bd75d1fd2fc7f281045e9408c2bca04015e5020141dda2617e83417fa05173a05177a12f4bfd061e5fe8945f681857e8005768005f680057e814a0f9,0x5073000ca0ea001941dc10e0141d400f283b001e50773000a0ec600141dc005283f0100507e0200a0fe002941da080283b4100507780b0a0ee640141dca4e014,0x40141d8080283b800a7a83b832c0283b8700]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 559 1809 [0x382b9a4ac1518258c112350ba6811407129c2bf50d2d4103ca74094bf67b3d9ee9ea5baf7ec48ef8062282829c57288f11c3622594e149e062b2a8512a82e0a,0x24ae85086210c401804064218aa01019543508913a8831ea0a551051003fc900a2680414c9354fd3219d4174ac13053302aa0822b04d9305d12c14019543a601,0x2da0b9a4c30be62a7a890973ca114a70d951062045cd290840c66a85420b3c4550bf50a6d4311ea50c4848e3bc565551de2a9ad001e6004cc70501400f31ac50,0x5a5ec0a02536e9802de359cb40c74fd9061b33988007dc05057b24c016f17ce5c62a88a00fbaa2f65fe5730401c422d98ed00643a40e22dea53a408038210943,0x8a9da6208b6605112ff9a7067b2cc0a6cb653d86140a0af75122ce580286a8048648416547fba7005bc01afa58517b29c64d1e1a66c0ee6229c975108653cb0,0x5511444c253f4d05335ecc0a443652dca7402ca8280e38850]) (by decide+kernel)
def stopd8_31:=stops 40 [0xbf1351fc4d5417f285283f014a507e0294a0fe14a061da0940c3b412818778051a8ee09900a0ee00112a0ee00a261dc800283b830c0283b800a50760014a0ee,0xb705f0cd1fd8102f7c0faec63fa608ff51417e14aa0be4c31fc53b097aa5228bd5291fe302507ea404a0fd04ebe5e89a822f44d41283f5002507e8214a0f948a,0x669e2f510fa80f17a78517]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 494 1820 [0x1d3314e9830d154775074bd6ca730cc7108c3112c74ac2186cb198f18049601d2708743c5fe560c1cfb0e7180742c0e5f8748c5b525b4e9ea5bd41d0b086169c,0xe562897a741c9f006242b142103a6e1080e0a5e1f01d2f0e4d8b6e6315a040f183a06a96dcc62b453821500e538aa0381a53881020295f129cafa123cb647c0f,0xa8ad225e9da8394e20c5688315a03e203febffe032f42074dc1f074cc39462da98c5681210380e89aa5b520ad462074fc21d0f023a760735d45680742c4183a6,0x2003fc8c78e938165a210391edfc1d4b7ff143a3a7e2588f4403330220723c02161d3b0aa868299897050221592e068a03446b1518aa0ea3843a3e04750c0e6b,0x5885f1581a28109ac501438091c2b34196fc442b036a00bf8500ead8467ea00a7b869103ab64210eab8754c3ad0a1f7ab6641d4f67d001e631c1403a560de0a1,0x1510eb38758c3ffa8ac554140446f7821ffab4204757c23dc56284973]) (by decide+kernel)
def stopd8_32:=stops 40 [0x5fa00c5f86305fec0c5f86145c86145d820c5c820c5d85c8fe15e3f86bc5e86bc5f86445e86445fd23c5e9ed45e9e205eb23c5e8719e276e1e276e1e2f43347d,0x14831761a617680317618c177b03176c8317618fdcbb3f50c5d860b92ec2bc31767e618bb0d78b90d78bb52b0c5d86445c86445d86d45d86205d8698]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 754 1098 [0x3d4904350ac4574836fef92c10088138d9104503ace3dd58a04350eb790aea67b9904d39b7ebdc758cac41a8811d6b54423dc56354211c1355a15ea4ff928a0a,0xd7e447f935120762c3ef1d77080761c1383aeea88a7a3de91b82785223de03b0610ff923afe1cf8ebb8f0a4475ec2213de0ebb803075cc6fe2408821421828f7,0xe2d7bedc0769c3b46361c4b704031b690aee44785203b3e47e920ecb81d8f02b58ec38444239efb50ecd8765c47d05a2088e1a5388eea4d623d4560ec98763c8,0x11fa4d41158ebd8b704774c7bd7f9208b01dcf0ee597bd03b8e1dc3096f5422661dbf0eddb1ffa48ecd8764d0eb5ff923b0ef7a076dc3b661408876bc876ac08,0x1077ac8f711c502b1420775c3b5e45389ac403bce10ed399c1de35437010777c0183b5609d461a020bd0a29e226e1620a5fe4db90e3bb61f7ab1d7b7f9223bae,0xc3c0e47a78fb8f0181dff0efd91c57bc4077dc3be6344f0a4767d68a2dea0389ee5b968ac4238ed38d7a413ba9100edb82741bc62a88c7a8203bde0e7a076cc2,0x435443c7e1e3b0f1b878ccbde0f17878ac3e148f1387fc91e0b0f0381e230f0f8160881e1b1b8f0b8875e14fbea5adac8395c4a3e3fdfe148f09a1c783c20782,0xf023cb61e5708790c3c1e047bc41050a04450c840457f93afc823ca6071f78f058781c3c9e113d411e0b0f038135f910f258f78a3fc901050a0444fc903c8e1e,0x147fecb20f278786c88310848123ce667071e6f7bf20efb8dc3fc44e03cd601e170f7c96804427b96f50503cce1e6308812d1e470f09896211c77dc6bd221e5,0x2144e21e234663808f3d8040479dc02064710f0f85462eea441f65913ba9]) (by decide+kernel)
def stopd8_33:=stops 40 [0xc716e38fe4b71c28b51c28b71c08b51c08b76438b7a438b734d1fc7102dc74c2fd00e2fc706497e37e38bf1c60b7d838b71c28bd1c28bf1c08bd1c08bf6438bf,0x307eec0400fd040051f203017ed0017e90017e901003fc90fe48117e19608bd1c7fa5b9fd8e2dc76a2dc705c96e38d34b71d30b74038b71ca5a5b8e0c92dc6f,16]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 883 1951 [0x2111f10df81653428a71080a109d441b1850428a7087981445b2fb34ea08888fc63a8a7081981414b5d4f605a85a9ec4682123e418eaef89460d402332421822,0x6c42185100546423a46bd06c401f724091fe218200a181090889d4b4ed838a03f71fe098e238b401fb8ff044050e4d0a00a8c5744ef88e1fe2b02c64a6253806,0x13de28f814b64032b91c07cf5bf6bbe4ba8817a0111df3dc10a0434471091f0b54a7a982aa6bc442392cc8f88441885510020612051df02c609ee01258298608,0x387f81633931043fc032b00e0802864220a4ffc40253938f8a48e1446a71f04a7bc5204a7b0f69d34297bd47fda47bca8f62044144a9146311c58205b7ee1d1c,0x88e2123f18ed5093cc030040c028ef9ee504c748e1444b31551148f8280a8c7fd442327509676c1c501518ff1d4bdca7b113fc5204a0473420546359ba277c42,0x8fbe1f7f9407a0a5f08cf8af79a2804368e4b82a86c040a4399f8c550dd4491c4146ea07fff47bcd624280304ef9ee085220c158993cc135e4b108e67323e22,0x46a009fc0780bc4101461c8333f53d15897374e59867c0f15804c6155100e53e5e926ced37057ffd7bc0a2847159ff79edae7ffea8f60b1cffbd050f2a128210,0x8421dd4759f3cc35149db104746c41c36412e6ef315da789a0a2765100cb6ef3e5986e8014f54551dd4152fda8503d54760182897e9864f0f351ce751de7cb3,0x4196de67d730dcc4ea2a8aa15006096a140f18c41b0be21]) (by decide+kernel)
def stopd8_34:=stops 40 [0xbf9c0051fb887dc428bd0028c1fb38017f887f040081f208009b9fb181003f4100c07eb40400fd0402d1fa901003f490fa48117a080103ec100987ea00400fd,0x56b0f000ed64c001dac00103bc00fc95e0056caff000af600261dac00183b58020076b03c5680dc5fd4005f8948ff08017f58017f580183ffd0ffe8c17e3aa0,0x30002b67680bc56f80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 1247 2005 [0x6e0188a78331aa31cc48053c03ece108e6f1cca720cb66b317a730dc28a118f0010300a101e6b898f0beaa0a113d41f8703ba8042e04d662f4e600ab85617ffa,0x990fd790a1f7ae0241f8b67d7bc07ead9f101ff58acffbc1fa70fd1976623ac7e7c2207e6c1e3f2effe87de0fc987e3d6d226a9a143ef1e0650903f160f33e91,0x3d54a79865b0be6ee7cc3707e2c0fe7805e086d03a059f10f8c1fcb0207f1dbecc3cbd3b8399fdfe40f15863377466081e2b33e900fe181fbf0fdd9211fb70fd,0x35d401f302533179330055c2b07e5dffd1065b5f9e5cc3707e4d51545507e0c811fdb541fd701eaa0884701fd308a7efb26093bf4d45d9d4619e6cc341f8f5b0,0x7417d54017f068a01fd316e8a78fe59096e68560fe187eac5b11f866539065b279e3cc3740fcd83c463d002068c4078ff18442055401f300824e8015703fbe47,0xc802fe141a6b25c2fd414ac430076c0183ee66fc508a7579e1cc551d8210aa03d41feb06e080307ddc08c0a4107f9c0253accc4c5981b8ec41003b61f7309ac9,0xff40a04440781338508421545514e77f30d1a83ffe0b63b10551180c820ffd804a755989833100fbb93b0dc4076cffc5a107fdc3fe6117fe683fde001db243bd,0xf0273d42b02670d50a05012b8ff4201feb207dec1e23a02571fe22085ecc099c2400e2003020095c807ddfa48a0f02570820d82051a8d621bb6202a611025708,0x57333dc52a8ee307e0d507e59fce4f46594e9f3bb997b3a88dd0059e03c0310fbf84210aa43a200b004aea9ce08a3374759da07c56014980f1087b62cedf9af0,0x43b1a8062604b9b8cc00ff08acd62180e9331d2013004cea8221887603500b0c007fa13165bcc402ae45ccf7f0803dffffe63b1551023f0ebf2402470293304,0x202b10138dc388e41855cb3ef8948066c8d97c6783ed80808d6a037ef1d824239ee403e145f04ac9bea77a93e49fca40a7c1946a88806c402e8c1372cbe3b8c1,0x33cf788762204b5eb3f148060081aa0b04408e2f880fbbe39d7c3865384363b104841021880fc10158100837101db5e8ff080dc8203301017812f88066c238b0,0xef865d0cab07f8ef1c47010308817c040ae1872f88aa7aea3fc205b00cd8470815d690298813c1025816408e21cbe027bd0aa15525e9284066c211eda05478be,0xcd80a8f17c6783ed80808d6a0bfef1d8066e928818c040b602037086100faa210102b8420202b074bada9544066bca7e0900c010308f705a012fd4202f1b403e,0x8f78ffcbe0412e44126208f10458821c25f40b2a26ee9dce4019b1041881fc7bccfa081ec0336081dc040e6117e311c5810378206b1033a1c120c2a64bbe5080,0x2c110398be203eef7e75f0e195e102f8ec41210413e209b040de04020dc4076d7a3fc5a0523c0a7967ddb3b94c380cd876]) (by decide+kernel)
def stopd8_35:=stops 40 [0xb76003c76803c28ed0400f1da1c6008f0e30078cf0064a57dc0047dc0057dc0078cf0019257991802bc334015e01115f498003b5800d476b00040ed60007e4ed,0xb401e2076b20078ed0e30078cd0078c94edb800f19b7001e3b401e0c93b4c8c01e3b4334015a19a00f1da01115a00f223b401e2077803d30ed4000f1da00f183,0x870130eb4010e00eb0870060ebd810e00eb6410e00eba400f1da00f6a3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 718 1016 [0x64220af4609e38e666a0b20ab0414e1124788e66414b727bc40f1f70828c08e33cf4f79b90c2097103d8b4807c67c440dea59dacd4b0aa207709d78a019dbcd4,0x267c9b5c9adc8419e10551065810bdc831c279e2a8622900b8f700c360b20c30915d33651e765283fdc20bf23905d887259e9d949b8c46693186ca0416e10416,0x738d8a0731c27ae11a3149e268c9ee68526185201b0061b36d910c36546d9319decd420e3240906f8836dc548fba10835d50834c06c730c27a6119f052f9f13,0x820fb06c3ba930c2d437504f6c220eb106b8830c08414ee864083dc1b8c111c408e864110798083bc7bd01e41ce441a620c7041668ce8641362042f821075811,0x77bde6d4628c201f0220db28c1a8811037736704080dd44541b8cf0e44421e3dc210b010838427ce29ee415605a4236056734a51e078416e04422103020907f,0x402c732c27de11a71d2ca37c9121372213310979108bba590d909584849def0523c3674b27bc0f121230b211f108d8211774b3519f33c9ef5ee2108980483cc1,0xf084fc77d2bdd042ae442a604120ff041f6efa4d98616a1ba88853c108b902c733c27ee11ab1d2c9db49c74d444296013f308851c4286213f08211774b204276,0x44810878216b242216710b1901b1cd30a01846bc150e7ca49ad28d9a44f70214354211f1b37692017042be105510ad82a84ffc53dc846c0b4846c0ace6aca3c0,0x10bb94062a9ee42e6034858c42764338900fb167af352c106c046fc10b7840b1cd70a03846cc5279af28d325010a3804848c6d6f127b900da31144366ef319e,0x8c143754553ca93969a84306063050cc2217f1ee7392418914fe1c86e0850d3a11fc9217b3abc3920ca700c11c7]) (by decide+kernel)
def stopd8_36:=stops 40 [0xc77800c60efd80031de0030a3a40061475820018e9040031d600fdcaf3f50057800b92bc2bc015e00fccaf001af1da0035e3bc0064476800c88efa410e00eb,0xd7b00063ad9000c75800c7ee759fa800c75800c17275857800c75803f30c75800d78e9001af1d6a560031d6003223a40064475800da8eb001881d60034c3bd00,0x3800a3bc70200768e0400ef643801df480063ac0069875a00018eb0018c1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 859 2145 [0x2fe29ef54c0a0206e10aa226900cd811ef1005fc8d8210330669840802fe0076c8a2256780cd8a3ff14c288f7808178333c8550a0802fe0dc280828066cad40c,0x3a2fc260823fbc056c36e419ee8be504b725d4f65a47c470d94ea5801218585f11ca1b0f65392cd6644418848f79b2596e8103b33c335c088400cd967d025420,0xf67bd3ff017ecf602a2cecf223b6f6bd96e89f49ea70e8beffc8e7ef015b0dbd4f6283d8284710f6026e87a89e49af480549801aec00fbe02da7bf796e126a9c,0x402c10be1b29c3702814cc0a20db38140308e60207e1035102036953c613c53a59fb7c88ef87fe2402b6b7012af67bed668337fe1436c9a836733f9802b62dc1,0xfbc03114f72d2dc7b99b117cc3a9c1d0652c4a70090c04f30104b08112036900e984315446388616a13cc0411c206a151ef52fe6900dda3193279808218336c8,0x2fef7efd8fb67a1ccbef7fec9ba67b05882b3948705764dee6d0a9723c06c7239ef0088c4ff70e7b1102f33d01118405fc7b94f627b01370803ef8de7687332,0x1eb0ffd020b103b33d01d7900cd804a23cdff957bc9e65332871335112cc9e6206e0066c22a4ccf7887fe0802b625c613c5ae5713223ce3de847b11033004464,0x18048602a418cc40fca9ea08fd91500622cc7d802b625c65a274cb6623b9875383a0c80ecc8a7288fec4015b12ce2a44a994cc059ef25802b65509e2dd2b8b91,0x82d50a80203086719209acc412c00e9a331ea145c64a114040c23398823900ddaa2423d20243084ff045da66b3104333a03972a7a884020fc5051fe1410e6ce0,0xf1858c2c652cc0a016d8365f66991f102bfc8b8e9121320749e5391f9f981402db245fa9ec280ba85a9ec04b690af322e224483d0e33c44b74d96e304032a804,0x127208284a719c9cd454]) (by decide+kernel)
def stopd8_37:=stops 40 [0xa39c70200728e0400e7643801ce00ff4af3fb0057d21c00e734d00578e0040e71c0261de807003bc7000c93bc6fc7003bcfe4015e3801839f60e00738e0028ed,0x9ca0800519cec800519ce3801fe9ce7f63801ce3806a39c7000b939c71a68039c7009873a01c00e71c014b4e71c00324e71bf1c00e71c7f200e71c0051ca3800,0x1960801da1960801dec8015e0028f51ce0028e61ce8000519ce0028c51ca0028c51ce080051]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 679 2233 [0x14308299d419be129c03f708088220232f01a684084311959d4464e23231fe1fe4b0231f541280286104f118d83602212f720f132242e29c8f8118b808c4c50,0x19d8032a83849a8466e401258430516c4be4f132836082333008900fb874030ff00c48438a9041b400fbaa2043622588f29cf40f042421187aa14da3c1601fb8,0x182416123470040610c4088896539867b88611a1aa4b0d88e47c514e16891f230314d791f109130eab074394b453aa890707220dd442a88010346119fa311ee1,0xb11bd88ddc8a7f791f411b984236f11b58411b3848d8c911af80b6d188235b1b235711a9aa2171fe3e4483c016d82a6c00dae4cf07e31b234f11a5914fef23e4,0xa18032b085c7f8c91217005b6129c8f882473608d7c05b61ff811cb8108d7c71b2016d8a7111c98f7811c78238b11c388e0c46fe446be142e3fc748909802d,0xce140151b8a9105b3a19c6406cff00a8cbdc8ecc11d788eac9088e9c046b642042188cacea232711d18ff0ff0239f54446c6e2e4415c4636007dc083fc44b06a,0x28fa29c8f1c2391f0404050d18e891f1236f709220c60d8060081aa11e18aa08efc091b5b859105f11dd8f70092c21888edc016d849600a181751438472ea846,0x89e5386c8f6ccf2be1efa7447ae08f4c3504470144f29ea037186791e78d85b0f7d38091e58101018c3049600a188308d0ca18471e23731af1088d6c1d560e87,0x1b23f724047e623ef2141b0bea1847d623e74623d10069c618841acaa08081841b0447c623d7083381012581457c1011e9847fe8a708f4ca194e0247be08f4c]) (by decide+kernel)
def stopd8_38:=stops 40 [0x3003077a60028ed049801da093003bc52c015e00734af0055e578014f30778014f1476820029e76820029e77bb3802bc03b295e0126caf0cb0060ef0cb0028ed,0xef0b50057892802bcac4015e004f4af0930057b20040ef3ff0057b20060ef640051dac81003b590200778858dec842caf0021657d24c00cf4c03519e8130033d,0x102c77800892c67a00058cf0060b1de005163b41002c76820058]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 505 2302 [0x21b1dfd886150d441b2a0ac1822a85fa86fd81b04453d4968960b108f0d96e883107cf8f700c37c18510d441b2a20c426ea17c03f0c3620de00c01035067b10c,0x8279ebba2605414014b147dd41a9e93c100c6c418027e258034e06a23d125d4125f0350431980a59ce7573b7995b28af93ca497504f7a0cf6089892d83e8ca18,0xc049cc1e8e44bc751829d444d544169ea40c3690315342398ece27aef50499c32620425be2dfd86ca354ae8126314d340198f68a0d85f1091c154112b886054f,0xbf50dfb108423a2788988ae8cf1420437af1028fb1a804360fab0553a585140ce8588e1b127b12cb70aa3200c04fb1061b0fa746093b844231c10080c8165004,0x3ec083130086c1f5ec70b89a0847003fe148086c33a0dfba8250ea885e9aa9ed053d8a1283142930d95542af6209e7b1a824fe02aac201f9c03fe40a9b3c4550,0xad84f9300aaf21084708e61d16a8299ed0ce6210c1297015142a2d41b6d3129307d981]) (by decide+kernel)
def stopd8_39:=stops 40 [0x800699de90015e901003bc9002bc902007780b060ef016051da080583b4100b0778a8802bc00e795e00accaf2711bc004f9633e9002c6780d458cf0990058cf,0x3b410009f3be9020077820040eb0400224ed040261da801003b430c1003b41003076ec0400ed040051d20800849de004dcaf8c00af8c0801de03015ed0015e,0x100b47682001a676a40400ed04009fced040111da48015a481]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 928 1192 [0x8112c28861cd208966186cbb900c01035410934c0b24cf23d12658931c4bf70083d53d518043631ea204049860249f004362f24a700c280d4b7092fd18531d54,0x20ef1bf7a33e210285224e3049be5510285891d0aa00cda32f0919e49b6447ce0870d682367bc03c430934cc18499e0435106c935c8932c41884dd42f9061263,0x6bb926d90784a0e404a0624ff1171893ec900cd824f7127991c581277893ac438927384850a4788741c2ae628033611e926d87fa5177ca3b3d11f5821c700cd8,0xd1005dc223c164a2614845084393ef4017708aa27a23cf1b234f3a8872c02ee456324a1ef483cc404633e088e9460928581005dc289e908f20c3646961017709,0x46c06ec211123b9dea822df10e9a9d10159078b114e09e8128b8d8b11c0329d12399d164b3d055dc551845c64116d8873d4e8809c6ed82160c36810201802ee1,0xd3011af88b9c414e3649ce24df0ed12958a72f9293855100081aa1b48f50596e8be08948c4a3e4018801d306c010304a3610860abf801bb541420806200c110c,0x22dcd8aa0a247b3bd50b22ef10ed8493bc83d129d82537053824a660252f1b0408840a29c11b2fa08bac43aea71449d6376ea0081a30742c0ac184aec1285823,0x1255708d92a98364a9e2fa0952c037611c59b1254717c27923f8904c03a1e478ac79080dd8254317c6a010b88f5c46d60877c0376120ab5a49e624e30ec253f0,0xa41b0bec188952c53a0920d695ecddd285845e621c80dc4a0e376d17c110dba9d0d4400dd8958c4abe5510810aa11b79043c601d3224f7087897c255b4600e98,0x61c12c1895fc204af6257710e8939c49be421d170acb84afc00cd8400bb895ac12b98256f12b58511f7821e700cd821271bf799f5188040cc18917e30959c6d0,0xbf04b7625b712d9896bc896ac8163a36159b0961844ae6256f091f9821eb00cd8849defcfa1612d3840968c4b3e23f712cd84965c4b2622ff12c784be4b16109,0x12ef8976c4bae212b3b92b7895ac67d186229c974c6d121b42188973c10538513c400bf81109580849c7bc40f125cb0b25c712e1820b300bf867802ee3de6c25,0xbb8981c4c06364bfe42478965836092fd8017728c14897dc204be625ef12239084bd612d30d512f384942c81ca709638418c447b63646ee7421ef00bb825e3,0x2a20922c488610a309e46f6087cc24ae641e4c261260f13058ab2405ec]) (by decide+kernel)
def stopd8_40:=stops 40 [0x76801530ed0c30028ed0028c1da34a00af9c00af1210057e20057820013e76d20400ed040081d20800849da08009b9db181003b41200803b4100c076b40400ed,0xb002beb003077fa0057fa0060ef0056a578ea802bc020195e00bfcaf002827ceda40051da6960051da34a0051db3800a3b401118a3b448400a3b71002b710014,0xca803077802b72bc364015e1b200c1df08015f080183bc00ec983be]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 863 2397 [0x570067a61b47bc98acaa0a759bbd50b2824e0912a0f44c4e08674e0931180987c6c5930d8417c2617053a759ba233c4b4c7ed2259e5184f4a0a0938269d14ddb,0x74c09323846c990c131f898ec130d9082131b86312263304fcc27bbced6628667f6912db003760d92f3898bc18f355007cda73ff98b470c80dd904b9e37ec01,0xacd03a801e70898dc130b8779cfcd225ff12fb90250c889c9b25bf12d386dc2f9e734e1b40206a8801bb13278992caa2102154ff9a0e1901d322887880dd8a4c,0x5913338998c13f2914126fcd3a12492f86f1824cbe3dea2005ec7a3b0265b0218cc4995c7b824fcc67e9350e09017f05f10081aa20d9329906c986c084f12df3,0x31980bf82fd4fba4484002060074cc184f49bd223b45397c996c0852a70084b133984098cba4cde266b00818519f8c803a6042c8304be74e6c50ba8f51f9c897,0x69b02044d2e269302260e012fb087600bd809a3c13459134382683205c333f64897b84b0661b9202fe7fe17c01db0133f899ec227244e26a7db350dd940933b8,0x1820e609b910be7b935590a30d8062e30cc750c0103083e89a803a6042ea2404d4e0130723eb91303226a3134f82725d09d936e4476aa17ce9cbe4cee04bfc22,0xa3843b388107b06759063cc99911b0ff0f40826bb021135b80d8861b107700600818030582350bf18208f504d49b534e089acc6cbe5b8c13d3dc9abc0186c764,0xdd77d787bfe099c41b07726b754420266f20b666c42c41b324d8e44d8626bf54403ee107f07dfa1c33bc1b3d26b70e2cc262407dc24728ff46c095c133590858,0x1d26bb460ba6c13d77047fea5aec613398115cddc4798e0d48726cf0350072dea0c9f0906d201cb12f2915f36a072ea452a9ca084f1365bd0257022382ea1b19,0x8c42116404da60d8538a051dd14aa20a661b40df342c421c1f86a7108f496825a4d89a70d994136b9212191519b4dc0441538084181a8ce292a521e89b4c06e3,0x2a137389b8c086c42c720c109306c9b7d18844db6027980496108f020a67]) (by decide+kernel)
def stopd8_41:=stops 40 [0x300570a9802bc010987795c802bc7f4015e46600af253005780dc57d40057a00040ef0014a57801292bcd14015e008c4af0130af2dd00578031a8ef0990060ef,0x15e57600af16500578c6802bcd1c015e006a4af009a2578cf802bd01c015e50600af3c30057858802bc020295e40200af005be578a6802bc75c015e008d4ae15,0x49861de29630af1cd18579578c2bc87c0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 546 2490 [0x80757ada8eeacc013ec419e8ec17af31667084b8cd93ba457240e0c17c02471d935126327b9066cce3116e218841b0074c618aa7a200d3ac3114c3106caceb1c,0x4c2f8aa7a203d25df62089a47422a76fb016097d082524b6909da4166f2033cc03764211edaaa01618c7934245a4d2406ec9acdbec5f24be3ba858cd59d44202,0x3a6c70777e6819e84e785c33167f084f8030040c23dd8190471628bf538e66c989145d4a024b084d9d033dc3500c4c01258f694425649118292f8ec0508a0b7,0x10855896878e65ff72c17c332f9353ee0505a3de885589e253dc7602220c44c49ef53d110ec41ba883acc00319219c400818d80c362146c78c12d4dd9d416830,0xe10065bd40f53544205c63dc13d916d90361c9935223d16db09919638803ce00c400e9837510b1cf7a88553d31c01a7230c2fd444dc92c42d1e3d10ec4217cb7,0xc0052c0944f72d00a06711652d8207a8c400d3834104360a030d8857b1e30080c819e98e00d3901b0266447a20079c4188a70fd2630f990403531ef5043602dc,0x157b104f3d8b0115cd36788aa3ba81e167f0d3a8cf03]) (by decide+kernel)
def stopd8_42:=stops 40 [0x6230af13d18578498c2bd91018779ff8c2bd9181877b21430ed640861dac810c3bd913895f4930c33d30cd467a62030ef4098619e98c0c3bd30a1876824c30ed,0xbc544615e39e30af2b3185784f8c2c67d21858cf19a8b19e13230b19e406163bc22461633d00c2c67981858ef1430b1da086163b410c2c7785a8c2bc494615e5,0x4830af480861df6080c3bec181877d81430ed056061da0ac0c3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 548 2516 [0xb4456492e314622600a5803108553a4c14cf6a10815a9a09e61a202a2d41b6531082a4c0052c933bb8e169316078ee50058c083713047b414f62d1e5b84c0f2a,0x57ea899c407aa8802870682118e082d9401331c1460a62a821689106213b51084083395920188ad90b62e4e2dfd81e542b855ca00cc7b4501e3b10902102257,0x200c8c933ba0785016308620dd4d05f6bd815f84b72981e5550abd8057e09e7b014b008ae89b3c4551dd40f0b3f88420513c44c0b519eea1080f579413dcb0a2,0x2906200c344019192a88014b209e8aea64caf8029600c1a96e14c7040dac9da600318108e7260a67b42b9880afc202a0a2544fd7db298050e040d278e8acfa4d,0xe7c111e89f182519e67c53fab623d1bd448d83b87809d4416aa883b650860899d0639dd24188ef90a85712d8a60794ee9421895ed8c421f51d80623be4100a58,0x1d133e223cf7296c5008a06a203c01f5c1e]) (by decide+kernel)
def stopd8_43:=stops 40 [0xc61df4810c3bc1101875820891876821930ed400861da1860861da08c0c3b76021876821430e90421230ef1826e57c61857c60430efc030af6830af041a630ef,0x57ce18578908c2bc104f8c3b69021876822030e90421230ed04304dced8c0861da0900461da0b00c3b5a02187682b430ed041a630ed480861da089fc61da0827,0x34a2861db3850c3b488c50c3b448450c3b450c98768618a18768a3030ed1a518]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 632 1474 [0x4fd186a77510061a13ff8b601802ae050802ae00c5515434404f4e7727431ee00318d259e94e1fee00318af84f46749cfc4b3d29a53dba822186a04080667c,0x5c213c9ebc4e9600cb505f77196ca04c08b70f4218827ab3b93a3904f280f54280b057c6794038a70f8c4211a8a7775004fc0182e26b64fee1280315f0beec43,0x8d8c282f140d8109ecd693a7bd29fe647657cd29edca0bc93b2d941580157204f711e086c776ca09c6f52dc450460f108a07ced082140d8055c093d1fef6c4a0,0x814238a10c4ef644f4507e1171b259f09fed8893fb90e8aa07a2607141d8017767d086095f28375b05171ba00c4027e40c49dc61419adaa95421d80620052d18,0x50163719e50d629c3c9e50ce1d95f286304f76749d5c33c5c6c2e2e34a7b751106142f89e50b628575bf064dccf86c978c1e50a6421a96ca13c67d00a45096cf,0x8271b88a21c1e20a20c50fe0a19c8410a1ec3189143b809dec13c9f0c4ebe2d8b9190a41f3fa006ec02ae20c56ca04c6e5b9439954413df9dc9d6c209e50deb6,0xceaa2d9449805c9c13c9f2c4ecea8e803ce0288f143d8286313f989f1c4efe2763050a6284b5b1dd7ca7b7288f024027e2d9445801572a84f11e086c01575b2,0x61b85f00c344418aa1a8131c0304a28c6e53bb0352761b82004fc204a00c97a02e663514eec34a27c00d388310ecf42fd4484027e2be07944d904faf944b8585,0xda86e08013f461457805cdc68814018dca7760682a8515628a720]) (by decide+kernel)
def stopd8_44:=stops 40 [0x2bcc0cd47784c9818778ca9818778c2b72bc364615e1b26061df08615e3b26061df58615f58c0c3bc615a95e3aa30af40318578a09f1876d21430ed34b1430ed,0x8588c2bd014615e40230af185be578449018778a68c2bc75c615e2a630af2b918578fe8c2bc8cc615fb8615f50615e8080c3bc294615e68a30af231185796e8c,0x31a30af34718578d48c2bc67c615e80e30af2831857]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 522 2604 [0x8a982599bb82638220dca23ea01d580f0083307a04ae102027e4ffa34148d83b87d43440027e047657c0d047b6d14eeea20069c50d0be57ea2118e8432be4188,0x1823b20c13dc830da8909b81a15d30c286e2c7a88146ac7a868800f6c050d559881a868200318f78c57995f1ce74b37442cc7a094e6f511a23d77011ffa96bb1,0x28692608aa7aea0beec27a40031853480157241268b3f9a213ea00ab847b9d6ccc310847b6a0beec0b18af31080a2196884683aaf310050e20cf42f81b516662,0x298688053a88599bb7f980a59211e83a3b4051d88a1a096eaa08034ea9e89ee06e3a862bccdc778e0eaccc033d104e581081052dcc5f668af98aa0031804fc2,0x803ce00c34125988af9067a265e043186a11862045b88620f4f00868ec64ebefb304f4052c2e9674c70079ca30d0431c0069d53d31c47ba20cafd4579d404e31,0x2457c0d07b980a590847ae]) (by decide+kernel)
def stopd8_45:=stops 40 [0x51fa0a5183f7602947e829428f99580bf6928bf3cf045fa98822f5db47f34f145e9a7822f4d3c117e6d260bf76b1fd4bc517aed23f90f8c2bcaec615e2ca30af,0x2fddc4c17e3ab28bf9d2851faede28bd9428c1fb3a517e0a5103e414a1373f6302947e829580fd680a51fa0a55a3f5202947e9e7822f414a207d829530fd400a,0x39a60bf4d91fe56e2fea4a2fe14a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 503 1496 [0x5689081e018574a712103410820182082b608aa6b42aa25505090a4200c428c304070d25e8141b5050ac0d050ffc410915f1040f5186e3c6088c70403271ee8,0x39c022a96d08242ba29c48053c06d414205886ec310081810aa01c31e225cd617c031006229e30a38c09dc4840f00c129c420443055b1285f20c2728df0088a7,0x85554070c78897358037600c55114e08a38d689081e811c0a3cc215d29c4840d10c113718828ef00bca7db01ed9780ed8113a84031002ee8c4210a31dd14758a,0x402618aa1471a31af9453a10810b4c3133a144188a700c1a850453906146f810d154148a720c1a851be028229e304a3cc5ba57453814758b60883621828040c0,0x1851f6133947b842b01af13958b4022f0acf4551d35cd617c03044705cf973585f]) (by decide+kernel)
def stopd8_46:=stops 40 [0x3f1812637d3602fda262fd2262fc57c7f15f045fa613d27c24d313ec931037d926306fb24c28dd640931bac812637c7ac5f643d64f8a58a2f452c117a29608bf,0x9317f59317e3d23f8f4982fe926146ed20498dd049881f318126374126c07eb40498fd049ad1fa901263f457c117b4812637c126207da00498dd0498c1fb1931,0x1305293e98c6a37c365313e1b298c1bf0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 745 2507 [0x112ba1290f210291f20a46c1bca45c829131487a58060aef92ea0a28817154d74289704a42c520e35ca290856618ea25c5535e30a40d50a3fc0bf945de418ea,0x8c5183ae4b9062067f32e6317fffe963a5505149780a4ac6382aa14938291f23d0b546148db1c4ce0d4291700afae4a4ac524e12923552ba1291324638a0d712,0x2fda8527e17f3590621d2a11f84d4290302fe51fe43f801418100e20293b21718b9dd403f9bd14a5c422040a4dc526629034fc594fd797299524195423d9f80a,0x4a57dae14ada5c58afe14ab9053364032d1d70085d2e6b5510ee549be52a68c294f200c1294b5429470bf94a180325c502421545525ea2fe221dca85be6b8c15,0x9184052e6059060a56e94b787f48a5ad2e229e85852ce2963148590cb8855050eba299d21fa48285685fcffe906ba86094ad803116950045e048053c25fdbf50,0x801f30ae5cd6aa21dca937ca64d18529e4094c7aa14c585fca61d188d614c1aa21d2a12fffa4a101485908a41c87f6fc0614bf92112103c614bd857f74a5dc14,0x2c617f44fc6310a298703fbc9554744d6533e298314938a8a794bb817f296b0ef05014d38a68c530ed62d2299f4b82281299b039491914d090fd652fe3f894cb,0x2fd0a3ec80a3dd51bf100a980082c18e8a52c908154414d9a030215d3f1378528e14210354051ee05a29af14d5b5ca68c9065508f67e208aa08035e0d298c400,0x74a55c019e9ac4c3040a6dc052a60de2338080884002a640bf8a35800a98a53c2fe3a510bb09]) (by decide+kernel)
def stopd8_47:=stops 40 [0xe853822bd936046f8213d2fc24c1176c81103ed902307e99b8fe08cdcbf6580bf64d0bf13d2c4f8499627d9102c6fb20458dd4c5be4fa6dc4fd44c4fa04c40df,0xa374509e97ac810e39da14e08ad6414e08ed640971bac9b02374109e97a12608b96412608f9640881f208cdcbd185045eb20580fd64d011fac815a3f5924047,0x24cc17ea663fa99982fd9422fc29c515ac9b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 834 2670 [0x6b4ae8e2b55045891acd1292b3c8e88062635880c3b9e0524c553d775c59cf14c4830930a3fad797093959a4c339f53db4440b0d2e1ad050319a040045e285a2,0xc63ba108a8578e0a5188443055c158b580aa81e5042d442102202ce14eda8b60794874500b700506158862a801e657074d75051401331c1408530059c16820f6,0x48031204ae03531d08b5a1585ffe8a913003cc92beb0c7552dca4380b38a210029e159062ba46f04016754c7d78ad040f1d94871280798b519ea210811d628ae,0x246b10bc58f4e80f699f2a03e515448d62c7885e9d48032d4824c0f1c81044ea0eb5ef253b4d5e1d1d0efdf5120ab76b10847aee84131cd31076a988452789a1,0x5c4021f6b8d99612bec8065a93bc03ca87d80798b52d045535822238a748676a4efb6079543fbc7d4d62b20c11140283001e62d4570740f2a2de50403ae720aa,0xa4f9bbc28e3d16ebdfb401e61114d0a98ab400b38441e4d08b305cbccb5960a45702888e01e61152b882525cd68b71d9ef0f643880e8e84feb2815d858f8c9fd,0x98a396eadc664c49ea64735185b3359a14096ba801e6e4c5655ec1041b4fd8263c5e4b32d98eb4f954e74b32f25899003cc2f3e3199acd29cfd8800f314495f5,0xf0e2f4e147bf58a760182aa211cc7422dd9394cd6857473de8a4c0f1c204a666335ac516fef05e8c7733f9a2dc401e39d3b4cd6281257428053c4cd62f457333,0x100798a0ab358e9d10aca0ceaa6b5198ea3123b3a0dc0f2828a21081a820828cd010581544ea160223b7f]) (by decide+kernel)
def stopd8_48:=stops 40 [0xa713d2bddcc7f0935c4fb609327c33c7f0cf0932fc24c71caf0a70932bd906797ec880e39de14e40af6414e40ef644171bec9b1037d38c7f0a73057b26c60df,0x822f42d4117e16a13258df1ff2c5f85a8ff963fc2d41163f48b47f12522d2fdddc7f125305f892a9a97e45a58bf0b51252fc4f5713ed84f49f7751fc4f471caf,0x2d48b4bf1ff1fc2d47fcbf0b577b2fc2d5de4bf0b5145e85a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 719 2679 [0x54400b38416a1054b68c4080b38b756e87bf2a5714fd840810534054a61001e631c140253eed60e28767f88031204aa4ce8504553d771762114f9b1c2a8f150a,0xc74202a7b18e8b6554602a7318e0a04aa7c054de31c148995518aa7c803cc0e815358c70550a99c20059c16822a6314ff8b718c56a10059c099e954079e02a5f,0x284231c1408803cf1a222aab015438c705155380aa0c63828aaac554e100a0c22100466550508c715abcaa6c54fe2a030a26b7325e402dc2c922c00f30067674,0x3461de6b51891caaec0556ea8856ceaa2a9ac42f10a0dfcaacc855448427fd0ef0059c82aaf023bc1a896ba8ffa5ad2a82858e954155102003cc2238ad084638,0x7aa8aa0e3f595678ab2c2ef2ac723d46f9561902044218aa00d1921a84b4ac7318ad428059c28a7cbdde557e16fe02ce56ebbc11557856a1de2388ad5e200c40,0xca421de618ea428715500dcc8483063358b12ae7157182adf3a055b61dedf095958a57f20c7520ab5cff95698de6b0410821ffa882aaf03bc082c908e821ff7,0xf0d64b3be02e611dd35f515e0237e806bc08d6418847a8dfd7aa8848e41849cac131881dfac50208b35d44ef03732358ba7957b8abcc15779d6f95758d61292b,0xa01134bddd78b4201058514f97a00dcc8aafc08068cef108020b0ad1252afca421de16a8c77955faa01b98470597e4bc966fe00d78471beea01130210df13a6,0xc63bcaafc]) (by decide+kernel)
def stopd8_49:=stops 40 [0x1f608224b1ba801163741182c7e821092c6fe02c5fb42c5fa42c5fa40458ff11d1fc474117f6081637ec182c6fd81458dd0560b1ba0ac1637c544b13e39e589f,0x8a09f2c6e8209f2c6ed20458dd0440b1f208424b1bb181163741602c7eb40458fd0568b1fa901163f4129a963f4127297a23a08bd11d0458fd0413e58df0440b,0x1953058df8458bf8460b1ff58b17f58c163fc7147f1c5305f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 930 2750 [0xc9065508f5ff4a316b00c10402e71062067f69a631bfffd009882d5504f39a011338e3facc50060fbcd145257422997d6680312b8d446b01f79a11bd1450060a,0xf24bf5be2f6e50e1e2b31374d4c4ef00a0c2c7824bca22c63100899d403f7bd1aa47b401c6f8afe0afffa1051d14f00b9dac4088a7a473dca62df002e71b32d2,0x7788637cb4f11d8ef4206a15bfad4624218aa6b108f18df45a023b86dcb4f32e002ce434f1dedf13d962078ef01a856f80b394b8014190ba7b7e31de3a26dcb4,0x99a608145a1c12d64887780a87b7154014f00b39be3bca2df14728058e45d6208502c7085e2df4513725a8900cb4558042ed64ba7788ee1bb2d4ccb86b42d05,0x737d1537d1c4500b9c8d62f48a05ce071e6b428a7a979eca669be05ce06a0a1d68e296ba405efc0a15a1be7ff4051053798ad60e07731bea31230c46b02b7c10,0x17cb08be39d03e1cd6239dcd3661ecd3e6ef6f80636d2235885e2420740cfb9b7d3a5358eea5e517cb20a0e2f861be93bdf32a57ffd0200cd62178248f18802e,0xb25b7910be9b1e37d93071007cc0163857ac974ef0059c23b876cb7132e8d685a0ae6ef06f969eee07a778a33db7d4ba35a174f1082bbc028320459d52dac94f,0xdf2dd4d47455d45ad020986980b3844268439efcc16784b772937e53111dde800f36fcc552dc1426a67a64b36f8877a28b7c429ac568bac410a058e10bd22eb3,0x44281044702df21cd1e72dec906211100e91d039cc02df2f7ad54f5ff11be3793ac101635487006bd018df02670ff8d4d7a8209de2df41aca093bc288b4df289,0xa4b7d2217e7787b2d43878ef1d66843bcf7f1bf020b33d4281059be2c06bc0e8013395824873f44138aa0b0a08044c95ae810a69f88009386fa5fc099c202018,0x99ea2050098df31d0e822bd69de041697b4a7cb06f8873043a27]) (by decide+kernel)
def stopd8_50:=stops 40 [0xc4fbbf9627c634b13e352589f19f2c4f9419627c2c4b13e402589f77d2c4f844902c6f8a69627c75cb13e2a6589fdc589fa8589f4040b1be14a589f0993058df,0x560c1fb63017ed2c17e34e3f8d3822fc2f4815e17a60af0bd1456820bd2b4105e95e2a2b89f151145e8a8822f4544117e39eb89f1cf305fbc08fe43e589f1652,0x1202b07e8d3822f41585c6f82b040fb0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 622 2793 [0x8d7d628e91cf24c0b1c291f9e02078d3f685ac02c707bcb832619cfa9eda802c36b25d05122cc0167150207aa5a2aea2016721d459d4f4d7129bc031159c163a,0x31c37a7999ac1492e62102646814d002ce4214cdf510a6cc4fa970e507aea075828a6b0282847a38520e4ba1081124b989f32e1c88061c80a69ad6aa7ae88189,0x10ac4baa88c7010ac81077eb48f89e78e0ca74553db40758a5e98067a2f2e110ad62200c10f43204c711d3a6ef3e65c2947a2fbe131ea0b4f3337bdcdde63a3d,0xc117e77bc796fef2cb85a8843dabc3a55120abb6b98f108f5dc477efa820850aca6bb3ccf7904d685f8c0ae8442b35c03100a00c1461835044090ef40aa88c70,0xee018a932da108e782b814420497148188974ae8050a6c99696e284cf630dfaee988633a1d9feb5c12ba3a6438aa7aee8ff0162fd6c7a1dbff44beb855ec75e5,0x118f48a3e9a52e2104fe2b8b1d7859cba0d2e64d448087c23587b775182d0ec11ac0554194cb715750053c2b75f50403152607c616310acaee294c0f10c5539e,0xa205e2045a999f1d4082015daa2b44ddd144597]) (by decide+kernel)
def stopd8_51:=stops 40 [0x9fa812023f520217f3f5202147ca41092fe3242fd20d597e9034cbfb06171bf0ac17e7a63f9e9982fec0a5c6e82b0b8dd056081f20ac603f5a02b07e82b168fd,0x141a67ca45c5fb6485fa409f2fe9242fd207597e9036cbf484f65fa41872bd205995e902ccbf0811fd204097e9012e3fd2021873bc2cc115e902cc11de901044,0x868fed1717ed9a17e4ea3fa0041a67e82]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 896 2822 [0x8284b5a2dc44d0a7233432457d4cb715aa600798100c5c981f1929821595dd1ac28062d4cb68560533057103517260782856a9bb9442f10a7503809ac021f3ba,0x857ffca7a855884244b88274418ad1e94ffe287f0358310a119f043cf65e904bd2b820760c56810ec8306a5260b530dc4e7d46fc2da8ad335e30a3189d047601,0xdf689fd2b1154409ac7f52e93b10a85620f76a07f4080d13062050803ed420140e90093853b2885472cff510e972641462b0263088d6205e883154c7159aea08,0x986240ea303d06e7f770105224c64c093c2041a88e7bd0bc1040f0401278979e9b07f407d436e992f0093c218913cff6c63b9b11ac40bea80456017384015d82,0x807c4ab9995223536dd49cfa43d7558a051c081c2c402e6b72ddf43eafd855efd00d9c8560ae2038bd3aaeaa1e7fa88e703f1ea0968ac0441fed9060aa653ccf,0xe64fd4847fb62a9f5101e90127967cf513f4ff8127842705ba7e820ae71d128e7c7f152f0093c28cf967f40127837e885e8cf9eb26a1ea0a0750ccf93f93a2a2,0x7c615d3dc71402284242102023a086bc51cea312062116c978ac02636bd08f504e9134df4017588310ff5050907a63d02a60b5cee88e201ff1d3a36f3e038016,0x1cae96c7f4301e0451060807ba582814ac1fca092f5358865a883158a0403880d39fc398f03c116381f20c155108aa201c11321c115804c6100fe2846b102f0c,0x738ac3e23823b52c4420f43eac428c4050611067e0c0984802dc06857458884b9f18812aa46]) (by decide+kernel)
def stopd8_52:=stops 40 [0xe410ec97a0ab17a0850759f33811720842571be088bcbf044e65f93b8ff19b13e20a3f8728ff19b0237c107297e08624bf40086acfd0435628f9c0b8bf6d80bf,0x5297a0889cbd044625c8240d2f4b74117a085fc81f27e208bd2c3045e825392f4129b97a7de08bd046865c8240b2f5024117a08c2e3f5b02307e86c822f61022,0x40d811ba0b717a8010759fa801103e410]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 741 2849 [0xc76218851ac568423d771518b5a0618ce32a817f25d078810b85024e350055c2408be309c0d10aa0059c08775054b9f8915dc4843ea1552215dc40973c350ffa,0xeeaa017d8764b40cf4413a92e28b5003fc2694a47223b9281473d1d200ff1ac553d746a010f8f4d64b1d9e88021f08297a88031023500a10c4ae0188f5dcd67b,0x209b8225626bd73ba525976edce91256fca306e564188586b11f1e31200c5ae218edc86338caa06f9ad200c5ae095ed25c767bea092e0388acd7108421dc947a,0xf21589429ecdc5f9e7ccb4936e4f694b243de19d3a42b7e556818ad143ca1f5680a4c82eb42ca2adca1e3eff684417f334e5dd2490f76674690fab8cb64e2210,0x27bcb7a8ad0ac5e67cf79062b97aa882a8d608b7064c453f130a1ba45771210f20c2ea5057714e30b1869a10c0f94d0788a007f90ac4a53f59bd297ca792400f,0xac4a97fd630b6559814564ba04d25e9940ae5c14418ad025b9ef00c568c32d821a2f441830ae351ef045b9aaa0803b63de06cbd0ac51c5e85603a77efa8ac1a8,0xb38ea913a9b6f74a05601fef66b1d85021f026b17bb5741d734744a712f6487dd20c2f80fe6b73773a250ac26adacf79516e5762f0186b15d4010f85525c56ef,0x72e86da84dd810b82cb88c379077f3faf60a56907acf5876ca13d9763e329d5608ec5ad601fe1580c358a0ba418ad83ba85562fb6bd889584980a7993b4ef980,0xa88937632]) (by decide+kernel)
def stopd8_53:=stops 40 [0xf045ae5f821652fe936046f821a92fc11a897e4b63f8220b8fb6c0881f60822571ba0822481f229a08bd0446a5e821532f47f411720903cbd044665ea004b8dd,0xa40d32f52020d33f5213f97af0608bd257045a96d822fc4e4117667e3f99f822fc104a97e088ecbf229045f8e48fe39208bf0415a5f91c822fc104fae37c5e47,0x12020813f43dd2023f52021093f6324047ea4043567e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 747 2888 [0x2dcf780c3b8a2b00aecf8cb6cd4627f2f94863ab20c56805e25b9ef1005f6075d4097ce47456249a1930157082ada84dd810b858c39b1e2efc9fc3d58042e2eb,0xe1096d004fc1a2f13112014f0204cf91872da5b022f0d4112471002ae40404a83351582649824bd4440ca852030ee5515a2a6feb7ce5c660515805ce454afac1,0xf6d4971d9ef30cc7159ae2108f42d4835c03100a20c0704f78ec559ac430631250c46b05fc2fff5699a238aa0a17a3de207471edb97e2752a810059c23824029,0xf51d81508b5d0ac2fff43b3df52d142b35c4240840895d0a04048311ac013b608a20405022c1109294597e2400ff1ae21151efff5189286235c1be17ffa10c4a,0x60813829ae6df387473df51d81508b5a1585ffe80312bda23b3df1884225f1828522d9ae018805144204971429714620d40281d35a99ecc400e99e6d7387473d,0x6912f4ae9081c8315a112fa8afda04ac52a8086e14c97966a2b4009f81a9ac42428a810664386b3de2068eb0c74221141a9efc75535a14206a8d044129af4d06,0x3c0a7f18830aed04a205f5461822b00b9c200aec1fffda27fa8ac55108d64ba0055c542b04a3b94a790d23fcfef1cfff056843fa11a36188401f2f4525e9d8c5,0x7b0abd8ac633c80d9c0182ae2f4eab48cf955443ffb063]) (by decide+kernel)
def stopd8_54:=stops 40 [0xa90104f9fb492023f52020eb3f5202207ca4049fe7e820db2f52020db3f46152023f5213d823f52027853f52021873b42cc115a902cc11da902cc11fa08204bd,0xbd680881e20ad2e3f5b02b47e8226127423c113a11e08bd0474e56d2041a67e820d3207cc6041a67eda0d32f5404117a4ea08bd275041a67ea404b8fd6c9011f,0xf1208bd058171fad81603f4b3c117a09e1cbd0421a5eb404b8fd6cd011fa59a08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 994 1587 [0xf8063a01278133e00bbaa1b9788b6ec2f4096cd88720c45b6ea8a7f33f503e5e8b6cc25b5e00fa2b5f14b98283f5b097ac3f8e564b310503ad0295ed8ba50fab,0xf48b74c0a0b5fc6c4b0dc049ef78bc591cc024f22dfde29781278d86d22dcf0127922dcb0fe5b8e4216cf8b63c08285e3a25b861cf8236049e2c3308cf96dfbf,0xd7b5a9d2de705bc61016d390bc7a56e9ac4307f48cfd445a02f0093ce88782e85bbecf882ddb16eb8c7a45b4612d93259f1fed88961d90e8aa0788049e005dd9,0xb0840173b5a1545629d2df716f98d616ed842dcb2396d5810477284312f786f80e0792f1d1087f05687fcf96f7a7f00aec5bd6056b416f180b75c216e391dd02,0x5096b64bee1fcb16b981587c0b7cc205e20445c0e33e3a8d65806772d8322e036b05e0e8b7fc05d648b62c805160b84a11c4be60219a6f8fe02f31e096fd802e,0x85c08aa211ad0a403ce106aa31d056805e814862116c10b84cadd45c1eb65c165616ff8b7dc547e42cb79c2edb96ef916e9a1cb73c5b7633e5ae6456c629773a,0xb0442db30c6da1c9fc40703c405c6603e4192f48b85c2b74b82c152385185c5e2e2b016d788710acb89c3f81e80b80c2044204e971180b87c03fab6897970d8b,0x828b5cc0ac03dc8518acb8fc022112e6b42bffe9030b5bcad024b9ae5c76a9ad0ae2905c6ed6ee0a5f50403df0007b8284f12fd92b10cb554aa0b5170d8b83c6,0xb07930787f3c00c595a05e078972192018b088043e02c1b6b297f142b8982d515a047fe0a17d4572f2dfde618209aea2b4050a625ff22d730a02b53171daa22d,0x1ad930b87f4cac5e306311ac05e0db01c15445cae0dc43065f185ca610c2e43210220b93cad88388fe235c030a17c4c26a8ad028b92c0a0b91daca5fc51de285,0x3a2cb99c204b9bd5108e20b96d504a88c30e5cd674b63fa84ed90e5cce401fe0565cc629faca61c50ce4130d8750ac4b97c172d82c1f15b38a86c530628f3143,0xe93079747803ead05d16d6859743855b974183c7de5cfe2e7b211015b98a63cee50d60f26230fed83eac56b002830172f80a89c210c6d874c4b1e173b8342e73,0xdc4599629e5d260baac1ba45d4e771210f20c2a3320ba8cee5d368c2e9f4616639007974790780974d800ff0ac4ba5c53f594c98a1bc8989c007f90ac58315a2,0x158bccf9ef20c52f15a00c2a37235822]) (by decide+kernel)
def stopd8_55:=stops 40 [0xeb3f6302207c820e52f63020e53f410c497b1810c49fa09e64ad04f2e5ebca822f410d5903e63021ab3f5e4c117a95608bd04f225e8278f2f5e34117a09e2cbd,0x20997a09044bd044171f2d81103e41084ae3741084903e4f2c117a088bcbd044e65e8279d2f4113b97b19e6c11fb1812e376336046e821052f63021053f63020,0x14812e376936046e8231b2f410d497a08d44bd53b045e92d822f41]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 678 1599 [0x2f541af18ac4babdef20c12dcf7d456812dcf7a062b4c186880f9954424181e6b408bc345e8830a688f7822dcd550401db1ef0365e85628e2f5511ef116f515a,0x5bbeb1077455cbb2c043ec78ee1ad17ffe3c97359763801570c9992021f085625d864bfeb296bb80bafc2b25d175d92fe5d6e0c79ad17ff810f81c4202eb3257,0xff17718bb7d5042edb010f8402f07574056eed653362877131980751c140b8fc5af67745336a8acb91c8f7a2ed754b72ed3038bc064dc5d9e750043e154971,0x8c563a5d76d65346287f131d9460a3807f958c998bbcc9c32dd42eef2b17822eeb1773810a0bb6c5d962b53151f82ec3175b82b7b00b38a67c143dad931b902b,0x2ee708215b12edf152381c055c03e60bc1d2e2327641f3fa2f03177f814ad202b7f6b0a69c82883084c7e1158a04b62d6b00ff0ac064dc5df605db60b2ef7021,0xc4c20446b2887132384017d85621ac0f0055c41828bc0c82eeb08b101f30db2ee36b1101f30b193f63d13f87c617878055c2b2f0b6b03c07cc5dfe2ef7173384,0x564bd445706288b00ca1954568bc8c9bfae4c9e2d870178f85601739178d92beb825b9ef10ca18972d270acd64c962d83240c56812b11ac1782adcbc5c1e7bcb,0xc65b97a2eeb0172f8a96c5ba31e5c1e42396cbd0c5e7e2f3b179b8172ee708bccc5cb62a5716e5e5e2f2b2b65c16104aa11acbc9c0a30ae1c511e8c2f23178d8,0xe717ab916cb85c80ae3c512e159ac45ea63595c58a24c5a09ef2dc565e9e35ad7510acbd2c8345e8d605dde05e7bcd2f4714fb65c26568f7822be6a20c12dcf7,0x85535803ce12d970d85597ad8b99c238cc9801]) (by decide+kernel)
def stopd8_56:=stops 40 [0xf1211d327c4849f4af12122b2bd4f47f2db045e89c822e4cfc117a08254bd044765e914822f4724117a082b4bd239045e8209f5c6e8bc822f4116b97a08594bd,0x46e8908a27d3b48ac515a24245628ed14a7a5e89091197a43a28bd53f1fc764517a3b228c1fb58517b585183f45d47f9c2ea5fce2172fcf147f14517c4845149,0x9c42e28fd3c5145e8a14527448450a29ba3a6289d1211d31]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 610 2951 [0x2dcf780cd98bcac2b2e2b0d52ba1425ac0bdbc08bdbc22045a408114732eb0cbe7222f6b17b3804fffd456812d7a8ef1597b19025ae096e7bc45ebe159400f32,0xe0750884082c417c18bdfc1737851799a5c408c65b872f7b0171581c4055def119ab22e53079713bffa2f5717978bc1c8ba8c5cd687d73df52dc0bddc2b2f732,0x66fc5cae2e3322f4317c78104f788aa5b5ac117ad8bcfc5e160517538b9cd0facf7d4b702f8b0acbe1c8bcec95f596e7bc8305e8b65cde35c119b3003ce4335,0x72f9b1ee41826b9acf455bcbe7c5f3620c43b3d25c6097cb8f7a8201c78767b50d012f3712e25aea80bcdc5f26872f2705e1ed6bdf6e8baac5cee1d684156fef,0x80f88029303ed442901f0c59837e338e74054c8be8c02c63727b7d4c7980ce192f446b15bc1104d960a3414b04be1353d0062c6b1372f9f17cb88311acf49713,0x5c18c46b151869389065b1ff938d400f7541408da80e07d9c0f8009385d97d785ff97d589c57e5eb914ac0f81498517d387500a9836301dbf0401f31c0725a76,0xc3725c457a478e458cf9904beb8a2fbb17d9a311aea1b8a02fbf17dd9031bf0be0b143ff5511e33de87038f3b47bcbeffea17db8becc01887750dc0310aedea,0x80467fc81c3e5bcd6ed4c79b7e38f8c35e19457e16f146a10aecbc525bc67dc80062dac4befc5f6e3]) (by decide+kernel)
def stopd8_57:=stops 40 [0xa12a28bd23b145e9148a2f4505697a47228bd1413eb8dd2d7145e8b28a2f6936146e8d48a2f4d44517a82628bd411145ea9f8a2f45d4517b385d451fa42e28bd,0xaa57d61552fc43c7fac21e5fd630b8ffac60b4cef1553057d61553077887982fc656b17e1b358bf541ac5fc2ac5fd61d92fde8c7f3c717de847f79f1fcb6c517,0x12dac5fd63d72feb1ea97f58b4cafac2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 711 2853 [0x51ff822be6d415504763ff25e09a2a30d27103ea57c903e2c77fe5f9643b2fc70393a6fc0f814985002c611bf1a033a225f8601631b8ab795bf1003dc09aea0a,0x6f11581a80335a358ffea3b117e9aa0a1d8ffc83050214087fe0351d88bf3c0a1d8ffc030554d608115477d41408ec7ff5003cd535d0214039ac7fe3ba820183,0x12b8403a3403f9d582815807c054c6e5fb60163017eb80f824b1d1bfb4413aa881d158d44024e01c11da96284841e87c411a6b568f995ea4107b6f142b15497,0x622580b18d888e85a009fc17f58bf8c697eb844b743e8445ae8ab3598e088d608855042feb22fe71ebfeac1d2d4ad0848d70109c058c25fc63d2fdf0ac41104e,0x72ff717f985e890315a17f78410fa744070049c7381f8e92b02670820153234148d83b8788b10be9c6d1fe291b067103d02c12fdb10e1fe139e9b001533a07b0,0x25710e17f989c038b00e3aad56014984002c6f44c03c180592060887d997321f126e2e5391c9e87ed140a388b14e9b8a30071ea25efe37e1f460062fff05ff63,0x57704c70441b97fd807a8082603d2038b004aef45081d01534617d58115dc270049c0d487f4bfdc35040e2c603601633a602e3013138812b8038b06fda88a280,0xc314620dc27b4417d413a00c1c18018100a99d429f893f0a1e98f50597ffa314fdd1000a9bd142074054d185f5e04]) (by decide+kernel)
def stopd8_58:=stops 40 [0x237305f9ed982fcf94c17f09717eda117f093bcbf849da5fc23392fde947f847b25f8cac22fc366117e7ce3f9f3982fe10ec97f59717edab17f5b517e13358bf,0xf283305fbd4982fc264c2e37c2c4c16ea8660bf201305f93c8fe4f260bf19530b8df30a125f983332fd34cc17e6063fbd38fe1b2d89f2371fcf6c7f0d96c60df,0x7ba60bf6c6351bea8a60b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 735 3079 [0xb04437e08058c1447a007b81670372500e840aa438a9a9f87a86638c620dd942a88550464d00a983c440b104e21880fda819f9e88081f0aea3588104053d31ed,0x4cf6d2d442382a8ac4924370ae8886387fdbfaa02a0502c15456221d281058054c6f2ac886189fb7e35100e007b90b388f5163f3cda809823d7700f700a986a2,0x6f482d9282ba221961ff37408de90082c1a6985a1a016790a62381bf216c628c38240f88015305034c660da6b25c764b341359eb7f504e0929e08109a01679d4,0x411054c40801fe67119cd61fe3b8c4ce2a88073d770422fe00d7a1d03274f0ce6096b8bf882a8837a4101058110cf13f37962c50016e11ba020b05744239e018,0x2159ac25a935086b8f5bf1a8ac764b00cf442b10de0981bb23acb512051cf471000ff6b68e5e2996a6310847b688e9bb26b258ec833d110811a081a8027f0895,0x51bd0a11e82cea3075cdc040c0cf510a11c36331ea2275059c4706fea4b1222a62dbe26330099c21bc01af438acd628d71d87f806296671c04f40767047aeeaa,0xea2428c24c068d531cb5102e94c8a1e391258914805cc6b88170085f5a6eb86215959c4d71d87fa86638aa7a0ce8a6f4210dc5826b8800ff24a2450f149ba95e,0x120d048304c310acacf5358ec3fc4310aa8815467104]) (by decide+kernel)
def stopd8_59:=stops 40 [0x5dbdd8fef723fbdb8fef6a3fbd98fef623fbd78fe81640bf7ad1fdeac7f409205f89c982fc254c17e47660bf5471fd51cc17e60d24bf3015a5f91c982fcf747f,0x1611fc295713ed82949f0a5205f97c85295e9ea14a57a798fef963f913902fd3c47f7c91fd034817ef8e3fbe28fe5ba40bf7c31fdf047f7bf1fdef47f2ad20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 577 2869 [0x1802670823b0ff10c4ce2009f850066b118eaa23563a50c18c450ff12303f094cd547626f006bd0e2b0c17c04ce15ae3b0ff13a0855081133a141bc0c16d1851,0x473d3b968500bc306708c1ace94f1dab005bd2c14230670351d8031e41a080315d447a225da20a210819d1ac1287fd4762077e006bc38e4e18218a663515983,0xb0095c2200a4c0fb52dc030053c1d6e20c0f1215db25e67c962099f97a142ce79df34016f4b0520063c8ef9a85081dd4572f04d64b824b43b0115a11061a60ce,0x9789677cc1ec2004bc85621869839816b5df962c1060e61183b9d04d6ae58289677cc1cc2a9ad0682a8aea20059c20b5084638281306f54c7050061b968064,0x20612d11cf11eba3a5009a71067a3b074a08050e259067a1e8830873a51a8043e04c20c7a282a865a60f640516a891cf1480dac0860f60307f5412bf2db2c14,0x68a10d16184b803fc61260053c2a9e82ea0308f63c134c51af30ec6cac21ce1406116c781b18a35de00a1c364e10e3098478c22c8b680b38022f08560b2dc140,0x184f8c26c2d035003fc255cc059c1a52843e44612459]) (by decide+kernel)
def stopd8_60:=stops 40 [0xa97e80874bda8b89f6d509fa81d65fd47cf2fea3e697f50584bf0ed1fc3b6a17f50af4bfa8a1e5f92f8fe4bf50bfa87d25f896ee2fd0105c6fa06c40dfa840bb,0xfb63f919902fdf647f7d71fd004a93e802b49fdcb89f6db89f7d5dc5fee7d32fc62c7f18bdc5fee1612fd44f717fb89a4bf1ed1fc7b7717fb9444bf7d11fd016,0x40f205fbee8fe]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 901 2493 [0x800b38c2cc0614e02d0718459230af01178c26ddf869ce230ab1853902efc30a3080b014f200ff08576601670537e414658d4516368aa8200a7803fc90973f7f,0x4e7822188658fe8970098c015d8340c7a617eb50850051630c300e63c0c2fc73c00ff185d8c2dc00978f6d14418693aa86156a85a160c23c90b309f093f39e6,0x58861c614ed0261be39e0daa833ff88c78186d90311eda4b9ac5186b8c34d539e2f11c02bb0ed4b0c33c43a0140131841e815d854fe6b25d3b10c32c18638175,0xe0e16847a4b003fd7ecbbaf04082086146102612e0421004fe003fc576e1fe7f270354e7da06839dffe618604043ee7f7e8081cea31e025e0087c61b63d52e2b,0xb00157024f514608ec470b403177e184b8500b014f001fe142d1fbf3ff8059e15a8c3ac21873810441a22cc25d5009fc01fe1fc2bbb0141829c320a33c02e644,0x8439ddf986ba7f0700b0c61f6d62614e97480b0d50c26ddf9873a7f4ec402ae02c3061ee97177d48848438ddf9869a7f1441880c3cc4b81a61de3593d45182d3,0xd9881883100b191af39e7a61fe74030c3fc22bf11eba21a4e081879842116c1a88e2bb44061dea8ac9c4c2ac02ae0c27ddf9875a7f1d6088055c0586177cc884,0x782bcc45c7ae9aeb58988987602e6005ace8acd7af1310f1885b9e418021620cb5d029316899dc47407a611da9685504c41c0149aa01e9bd01630e9ac5602a61,0x44415df8082c14e39051a63427132741108f41b4bf01537862003fc61264202673aaa20426126003fc6bc50b005cc2013f9dd78a40188d7988b8e79eba545ffe,0xcf03131893b5a45a2e7606260c48c6f0443bc35109188daa184d908bd2405cc621601630d411d89138d45515443b162b35ebc4c47c623648045984992a801fe0,0x98958f4518938c3ec8c2cc209b62d230048e14624630f7230af4b9bcb47c0123802870a45a367606260114c21e61695411188f81184f96b2f39017318878058d,0x56418626656fa8b5c12580a981062661189b9d04d7572c142313308d742b048740c6234442008bc09cf75545600818c4bc03500bec0]) (by decide+kernel)
def stopd8_61:=stops 40 [0x5fbf38fed8b7c9f7e51fc2542249f14d5c4f8ebae27c75c817679a3f91a902fcf247f4d71fc54d713e2a640bf1537e32bc54df84af4d51fca947f30b1fdf7c7f,0x4aea27c2b7513e33eb89f7f51fdfcc7f2835c4fbf88fe13212a4f858ae27dfbc7f2015c4f900bf695e402fd657bf48fe12a40bf23b205fa828fe402b4bf23920,0x3fc8fefee3f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 484 1739 [0x8445b880310352d3d0408034ea9e89ee027bd4f49e08ecf7044e3e3d05016938142b4627e313b024e364218856b5c3727170fa096de6b35c764b8c46b98edf8a,0xaf1c51b6a8029e0de578628d754014f1e882d33212065a6286046f1016086286031475412bf2d2f5a4e4e960a4209c8c628610025e40367647b83805ee41695,0x6e31e310615e2f2f169b91cf108e8b21d52dc14035edfc314f5448b702f2b5447a20b55411541358ec9750411ee18a580700bdcaa3b1b3b20518a58d6240a42b,0xa885d4422100e2bb5df2c14379e31cb7400d3aa7a6392d1ef53d1d98e847a6382830b3179f8b4ec2a96e0a01af6fe842042c8b18a98105e7645b9065a810405e,0x4c56c2b271400c791df350802e35414200b8d501c974088573d1592c76419ea15824b040a043b015504462aea8027e3dcb7409829801e70de786f2c8c7462ae,0x13592c55]) (by decide+kernel)
def stopd8_62:=stops 24 [0xf47f80b1fccec7f8091fc25427c9f21f5c4fc038fe2cab89f1658052bc59600caf5071fe904a93f482b49f18d5c4fa8a8fe352b89f8011fdffc7f7fd1fdfec7f,0x20447f80f1fcf8c7f80d1fcc]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 324 3159 [0xc70502026882900d4c21518883900d4c1bc428400f385342bd81bd3b125fa81d5c51c562f40403cc2aa21d8222582201100e2b447c962d1c572f421581a3ff27,0x24802de960a3bea9822818035edfe1c47158031e4009f8f704016b18e025192055477880715aa88c70106c02519544638079e25aa82638ec0377202064400798,0x7a5df4029601402f19302ba14f874210ad5f97315df340a4016f4b050a40c01af6ff0e00c78efaa6201c568dfdf9602805e326057429f0e84215abf2e62bde68,0x2a20aa258ac0310027e15aed9a0332f44b8ec9752a8e]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0++(stopd8_1++stopd8_2))++((stopd8_3++stopd8_4)++(stopd8_5++stopd8_6)))++(((stopd8_7++stopd8_8)++(stopd8_9++stopd8_10))++((stopd8_11++stopd8_12)++(stopd8_13++stopd8_14))))++((((stopd8_15++stopd8_16)++(stopd8_17++stopd8_18))++((stopd8_19++stopd8_20)++(stopd8_21++stopd8_22)))++(((stopd8_23++stopd8_24)++(stopd8_25++stopd8_26))++((stopd8_27++stopd8_28)++(stopd8_29++stopd8_30)))))++(((((stopd8_31++stopd8_32)++(stopd8_33++stopd8_34))++((stopd8_35++stopd8_36)++(stopd8_37++stopd8_38)))++(((stopd8_39++stopd8_40)++(stopd8_41++stopd8_42))++((stopd8_43++stopd8_44)++(stopd8_45++stopd8_46))))++((((stopd8_47++stopd8_48)++(stopd8_49++stopd8_50))++((stopd8_51++stopd8_52)++(stopd8_53++stopd8_54)))++(((stopd8_55++stopd8_56)++(stopd8_57++stopd8_58))++((stopd8_59++stopd8_60)++(stopd8_61++stopd8_62))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA (LA stopl8_3 stopl8_4) (LA stopl8_5 stopl8_6))) (LA (LA (LA stopl8_7 stopl8_8) (LA stopl8_9 stopl8_10)) (LA (LA stopl8_11 stopl8_12) (LA stopl8_13 stopl8_14)))) (LA (LA (LA (LA stopl8_15 stopl8_16) (LA stopl8_17 stopl8_18)) (LA (LA stopl8_19 stopl8_20) (LA stopl8_21 stopl8_22))) (LA (LA (LA stopl8_23 stopl8_24) (LA stopl8_25 stopl8_26)) (LA (LA stopl8_27 stopl8_28) (LA stopl8_29 stopl8_30))))) (LA (LA (LA (LA (LA stopl8_31 stopl8_32) (LA stopl8_33 stopl8_34)) (LA (LA stopl8_35 stopl8_36) (LA stopl8_37 stopl8_38))) (LA (LA (LA stopl8_39 stopl8_40) (LA stopl8_41 stopl8_42)) (LA (LA stopl8_43 stopl8_44) (LA stopl8_45 stopl8_46)))) (LA (LA (LA (LA stopl8_47 stopl8_48) (LA stopl8_49 stopl8_50)) (LA (LA stopl8_51 stopl8_52) (LA stopl8_53 stopl8_54))) (LA (LA (LA stopl8_55 stopl8_56) (LA stopl8_57 stopl8_58)) (LA (LA stopl8_59 stopl8_60) (LA stopl8_61 stopl8_62))))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2504=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 314 314 2504 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2504) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x410a5e842d82fd904297e10a30af0010a57840852fc214417f10214bd0858152fe04c7f1ef1fc7bc214bf36b1fc58c7f1191fc214464bf27f1fd50fe10aa8bd,0x2fe2102fc3847f1f11bff0ffc87f8808bd8928bf8830af8800af8800bf88a0bf0910bf8820bf8868bf08509f2fe904297e10ba8bf0990852fc214817e10a28bd,0x96c4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1223 317 [0x3be4b48b6f2a02ab31e4969030d310815863ca550c79125cd620b9431a55cb42213e1d3220e18b25968e894f879c85d687e061c873cab4f88805e12ca05569f1,0xd4560a100bc2892e6b5ec17572d05b197358225677c5ecd4b13a90f329efd8205c105b7cb578f29a84ef99f2804fe9050533a4f622d4969d35653e64553592e2,0xa0d288b482e5b33d259df2884f8ac37251ac1028ab2d4339854fcb5018acc7a9ad0240810ab292fae5aefd496507599f3515ec559497d60192fd8aca0aa8aa6b,0xf1d880c92ccaf9dcd1665b877ccb054a49e56780614114d94d344c2f9efe994e6b33f996e9b3961cf4e67be20803153116d29e53dd441bf1310c4939982eae5,0x599fcc170f59057ed3e2084fac7926a9853ca4b93ccf796e23cea2b3ca44faa909a059dcf1e0f2cef873cd7a9ad77c9750553a9ae1bcf660a1549279a6185045,0x988554409fcc8310844b9ad0acb5102cfe6222594d7c742b31ea9fa60b2b989949acd7379329e0af3b782e256b1facd48f598c4d364c5749a35eb8a9eed21903,0xc2cb281f0a8a788bcaf607c4be4c701c2cb1d825a889c88561412c9f50277c96503f18511090e69f67a23935258a60c422b13e8960535d0834b504379aea2b4f,0x62813be4b0ff98c2fb11e940f8ac5008a0ca762165fb18810a2c80e4b5e816a1932e943788dc85962b0a23da403e53be142af61e33ed7f2c6a2101d1b9282f2d,0x532929ee529c1f622185330f662499faa1caaccc1997e5854b67d85f69ec85f65f1d90608969e92488ef92ca4394f29df0be51d92ccc662093efd895488a4947,0x377c99bcd166b33120aa4ccb563a77c96521ca7fb3d1a882f906242112cef8ec50908f15c92e7cc0928a0494af83ec4c317b9f425724b285f760908e2cb2551e,0xaf26bd70a32cbefd87ccf893e2a326bd794f9376533439a8cd8e61f7398acaa84d6cd3e1afac2bb56553a4a4b96e17de54fa152e75f58576ac4ae53e6bd734e1,0x52f7322e698ccb2dc7e9f35ad74d644d66b8eca1f49fa84b3566bd72b99acdda0cd6e6f734d262e61f999a7cd7ae15dcb29ec3ea9953e2b4be435f585761f02a,0x98a5ce566cd58b6c9ae67c966260b9c9e87c96e8a1dad7aec348ec472a17224b3d7d66f343985ecbdcc8b9a172a4335f58891acf72a63271484b34f8fcf7d61c,0x40c104930d10844ba99f2742db29dc87c1305ab7105387253467c25987d73905b644ee5d3799a8735f]) (by decide+kernel)
def stopd9_1:=stops 40 [0x4aa2bc3a5517e31ea8af0831fc7dc7f1071fc41d517f687f0bb205f820bb2f42ec615e002ecaf081765f880bb2fd505d97a3ea3f8d18fe2623f8428ff103acbf,0xa8b17ec9517e99517f29517ea8615e01515e01517ea9417e11517e21517e69517e1222f848aa27c245517e7d63fac17d60feb1513eb1517e1d23787]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1420 455 [0x490aca4cb4f9ac42f1d954c946b35c43b25817d8b21209f11f631d2504a3492c2a7d2a8a7c8d4d735a14f9572d5410e892589d4d456994cc4503e5112ca3b271,0x5e5a7ab3da97df8c28097dd65332024b2c403358b3b2220a2898125d7d60192fd85ec9415535eb8a58ed3a90d66b8ec970997d81bd2cc4a4fd42abd7d7ec0313,0x9a6297efc994e57339996e5f961cf6ee7be94a952c401889816d0a7b55222850441bf13962b14793598d44d7f2d01466649677ca2b11340b91cc66245a651ac0,0x67251ac76156a904117a1d78f34d53074cf4ca7fb572e4333de5b825f31689a8c3ca7d5a1d4927959e73496a4b1819f4caf96ccee65bbb9608e4f2b3d4392849,0x597524b8951442db20a3dfa50ff633324731a490bac1f96e33123152ad00260ac79a6a9d3db29c4c164b321c343d983652ce48ab432d3504962b4c10fe636522,0x5583cb9ac963b101cc7359325ca7b07259acaacb6f1c707352148636442b572ad54d64b8863249690512b7e9017d8aca151bccbe9358d2488062a8d2487bf751,0xa090be2100827b94467e45668ec5088f31cdc12ab10433d26ccc62f5bf0effbf687ecd49dcc67e558ec2853d9b951ec2879ed7adf946fa42eb07e5b9457645e6,0x208841a50c7a88d7285a647300c56222853dcaa3114bea049447fee51142a7929597e596e3f408f58e55186a1a39130c5eb7e12c468e4de912fbfb45989c4ab1,0x94d6ac44b1999f622eb4ac110a2d682bd9273c472ba52aca27cd72eb2fb15942b97220e8d653718b928af718bd6fc1e4663bb229e27c984b362257e638f2acd6,0xc9744253e6acd7120cd700c451bf126cea7bb6cc03159ac411a6b56bdc62f5bf07436441f96eaca4beb35c57b10a220941f620185a85451219fb67e7dfb0aecc,0xa40f22bf67b1909a1cc9677e8e60b902c8fbc8890cfc9ee55188baf2e5183642b3725f7f6165ca6bab81e4d1969280855ee317adf9b7340ec73f71b66c94d4c,0x990b3963ef2088afc417bd9e6cc69e55fa38f0d42038a8c453c48324f65bc85a4c701c288f2c88a4b1589f29397479b1cc7f9cb2dc17b7998f33d52e14982263,0x17bf642922b13e7baccc477c977f3a8bd663b18c2824f359992cef8062b3d296f1da9101053dd28282801d43f2352d3517d1ab93be93e142fba8acd4cde9b369,0x29b0a16a7a615cc45f3f61c9379822f92c29bf617dc2d3ec7de435988b34b9b2ce1672333dc465cd6ccd53ae9990a4a2027d9617ccc9f6418a59a051f49b4f53,0xc0cc9609067a3b20791408f31cd10c1f688317a6e09d92c4f98bf3659bfce7e7573217911cb35e7355f440c9054a2367d963b140939a4b024824098e5408a8f1,0xc3794f25a457ec6fcd7120e92c663a753e2b2e2621548ee4d7973204920cf4435d169ebf94fe62bf637e6bd1cc9677fa675111f26b10d29ea8c50a483043be7b,0x18e8b4f6f97d323f93592ceffbc]) (by decide+kernel)
def stopd9_2:=stops 40 [0x171fca0ee507f2868b72868bf3420bb1831fcd0c197e2d668bf54b8bf6ca8bf5413e5fd2545faa0eb2fd56a2fc265517e25aa8bf5440bf5428bd04a8bdb0a8bf,0x68224bf3530bf4068bf0c3345f9a305fec345f9ab05fb2345f9a945f1a185780345700345f00345784345f9a2a92fe05c7f1771fc5dcd17e6848cb75]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1159 563 [0xfa44051f828cc14460a1b05078281c1e13ee09c30eec92c096b4b84898a10cfde5b8c33a8addc94f8e851f8414761b8920cf45627c0a7b8b649067a6b13e6b8a,0x47a4b0659dbc170578e1a840505827ec2b099f0eec812de4129e0245dae1335c219895cc1cb7359bb79a411e6b3305c77650df48ac9614964f88523905219206,0x897358885614a6a8efc814f72dd1e62bb23bd221585278d7c7160c6fe4f7091f082234421bf9259388ac0a373a143e09ff52cc09730b091b17d32dc0f9acd734,0x1248304299c5bf1ea053195eba106852faa2b10aa1bcd7e98ccc8062b147b849389c437722186a13f1814b6572c031df925cd64332dd1e60b1df915852b8d710,0xe8c8ac962aa08685238f73592c6ee50e64398f7f9c66386e213e2b00a6f12c44331ea4b0d1589f0a431ae11d610ddc885614d625a2ce3206620182011c63dc6,0x9f0a5f7c4317a2e84477c140e15360a970877e404973592cefd477e4d6ac6302a4c088ac2a3c1516042585438171df9358805418551053faa053d83e14ee0a73,0x2c182650159e070acb20ac70056182afc0b8cd48547829dd2d544d54881a89005439d02aec156e0ab300e0557802aac154ea82e15160a734b43540154607170a,0xb276b0b234b858f84058d82c5c2100b858982c3c16160b071df102c0c057fb5857d95857b82bcc15de02bac15ce0ae3056f82b6c15ae0ad30219a91709771853,0xd335202e2b35cb5502ddc16e60b6f05b58420b6705b182d7c16b63be05ab82d4c169e0b4b20b4705a182cfc16760b37059982cbc85d9a9097b18332c05016560,0xa882e5c2b139f2cd6a5c7264032585c982e3c3f521716050200710b8712e4b02dfcfd4855f82a9c0a104e01706106f0b7f085614f69633522e20705c2dec4b9a,0x54b82fcb0e7c133df1a8902bcc070baf5a05d582e9d5106f0b8b217119a93d1595fcb4085d189750de15860aab241cf31cd75403504170b9f05cd873275cb5df,0xc7055780a9f20a93053fa5dbbc120810aa0442efc0e201816660ad70a596e89e8405dd91e905db82ecc5385d380a9f0084bf8c093dc2e3c3cd2165e0ad30f048,0x16e15361d8f04cb0301c180600bff05fd82fdc17e60bef05f5920be705f180bdf082f6c17ae02f4c80bcf05e582f1c17860ba305c380b835385bd82cdc15b60a,0x82bad8f079677c39e638e4caef92c1003817661fa925c70642d0c15ce050b420303c0f0e059f82b8c5b8f04cbefa27a10181647d7c0473642e4c351216760adf,0x5c41b8f7ca0af3055982a8c2eaa6b109ed9101c9c5c45798611aa0860f92b0a870860d8305c18267658df8c605f581715d4d64b02bbc02e220bb705d583785a3,0xacd7258a0c2f02e018568c0bf70e3c8613aa6b258cdc85af82c2c38f22883105f985616b60b0700e2154d64ba10c0c0f060582fbc177e0bbb20aa30bb38aa6b3,0x417fe0de16ce0b1308170c3700e4b00c3312ea302fec21585b182c3c20c71cf911]) (by decide+kernel)
def stopd9_3:=stops 40 [0x47f1035a5f85f8fe17e20bf106825fe41bf2082bf2082fc3ec415e22064bf803f88805ff41ffa082fc64c7f193105f881912fc98c417e22d17e6827cbfa468bf,0x30c417e205fcbf17b105f88305fec105fd8105f882c5fb2105fa6105fca105f4a105f88185780105700105f00105780105f88505f84105f89d882fc6b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1547 709 [0x8b626f915818ae9ee40c534b86278312c0623a5a2dc4170c430654cdf253c9867d9ee630301c145c44d72638061f8960187625d08606018170df53592c280b8a,0xb705c322c293330ccf724df22bf4321c0d49ee4320c18fe1d863d8a26456062ba7b958f9fa23e99be56ff3f29e6818ee0c730218de0c6b06338318c062f83c41,0x9ee4932506865d8170cb71e8659832bc195610192e42b27b940380bea0a129f3dc8a9864329c194603e63d40c9f23a1da03e193601c0c9702f71e19260323d2c,0xcf7235a5619e6033bc19d60ce706718337c066d85f366a6ca113dc866b80334c199e0ccb0198e0170c9b062d92a9264ac78661832fc14f53a4973592c76082b,0xeff3f97a506958349c01a460d1f068d8345c0689a3e0663805c32ac18f631e1a1e0342d2cb7a81a0e41a0627b9f45c553592e2a8ec96066385c33fc19f60197a,0x7320d6f20d6b06b38358c06afa3e06ad8355c1aa60d4f0b9c52965941a9616b0d474bfa3f41a860d3f16e1a768fcb10cc7069b85069985ac34bcafd17c78ed48,0x25b9dfa9e86cd8365c1b260d8f22de709101a26419961af8f7c32bc84ed062fbdb742b931c92cb720cf49c26a23bf52596e8362c06c380d8306bf835ec1aee0d,0x8319dedba1784bc7be44044a7cb25e9efe1c170dbf0f7c821b760db701b669ee6a4c7352dc961a2e04270c6316e90836bc01b560da720368c1b3eaf8806709a8,0x5db8fc037cc01bde0deb20de706f18449e5386ef906eda70941bae0dd306e78372c41820849753d2dc9c240371c1b863dc4068d90667869d4b0cb30193e031fc,0x347c3bc10c6b215c389c01c463dc363c419e870f8b705c386c1c2e0e1313dc92cc9ad20e0f0aa07058381c21c060dff53ce123ff70dfb14e1bee538499735326,0x4188397c5bc6072daa7a4ba1d92c395c3bc394c253d1c25c925c393dac392c1c8e1de1c8605071f810e3b13dc871b90719838bc0e21c5625cd61c460dc306c98,0xb638b05c3a1c1d0627b90e7f0731aa7b86cd8348c098e18de35a10e7b460a384b32839dc1ce60e6f54f71e0fcb7158735896675cba15c399c1cc63586e38365c,0x620eaf13dc82e80eab02f56e20753a5a00cef81a0ef45e32d27e2f29f2e7b90ea30074f83a6c1d2e05c37872180df7092d4819b617258acaffd41d2641d1e0e8,0xc32fc845f46a4fb6eaa23be0221d9607126392dc870e9712f266a5c82e1d8e0ec30f7c821d7e0ebb01d6e9ee445b92c353c080e6ac96e803acc092cef82201c5,0xec077b80ef320eef2407599074dbda70fe7384cb31e61c322953eac920775a9c3b9c1dc603b7d384876d83b5c1da60ecf16e01cde0e471ee20354c8337c34e32,0xd3539fce7090cbb06538320c18eeb7040821ef94078f83c6c8483c5c1e2610422de6390d5706938338c865865180c735ba00f0f0078583c1c4f0f03077f8443b,0x3ed49c26dd07b383d8c01ebe0f5b07ab83d4c1e9e0f4b241e8e0f4301e7e1079d83cdc0799901e5e0f2b079383c8d31c873f8399c1c560e2706ad834ac19ce0c,0xb05edba15f1e0898e5033da889c26a0f7c40192c4419e96e803dec01eee0f7320f6f07b5abeaa096e4ba8201ce60e4b12ec880d5f20ceb0d7c658661909d89a7,0x1bf6243920cf507cf907cd83e5c0e2c3bbc1d3e05c3e4c1f1e27b90e7712e4b3be1ace040734a49725007c583e1c2c0f8307bfa1d138488531c881ac6033bc94,0x7278f7200920cf446b05c9741f6e41f660faf0381dee1de6b27a9259df0d6b06f01cd1905c3eac1f4e27b925d16e1f46112cc872d842b87798f4551549ea4d6,0xe25ca792c10805d07bf83dac1e960f13077f97b3dc92c170c70dff06f190ec367c0e4e8a7cf72acf41740f3dcdbc570efb1e87e18b700fbf070b8170fbb13dc8,0x17b5c0e03086f3a5e922f90da30cff2ee7b31727b900fef07f580fe707f1a5c46ef0ccb53dc87ef83f6c2e2a88103f5c21fa642407e7a9e1f967757eb7e0e1f8,0xc32d09a0b87ff83fec5b931c8bc9620d6f10e08df8aa3b25cbc3fdc07f987865106244f7283ebc1f2e0f8301ede407a783c5c1e060ecb0b9ecd9d20e8b0b587,0x27b90d05c404c4bf21ea63dc846435dc2b046fc553592e89ee498e4965b86b988727b91782e201e0402c2b7040803bd040]) (by decide+kernel)
def stopd9_4:=stops 40 [0x45f84b05f842c5fb2085f844c5f84945f04945f84185784005704005f04005784005f84505b885c5fb6105f8809f2fe9082fc407597e20224bf1130bf4020bf,0x204c97e104b4bf0900bf383f84385f840892fc24c2fd0042fc206197e105fcbf082f65f840a92fc204197e1ba10bf743f84745f84145e84145f84045e84]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 2283 830 [0xbce4c787d983e6c1f0e0f7307ab83c6c1e0e35e59f20e203629e202ebce7dbd275c43a3c8d6838cc4b81c0e41bd6a8ec369c5c922035ed7a4955fd3cf5794cba,0xdab172c880d7f3b952e78840979c98f17807f5840ad6f1777b5e554131eb5fdc7d6b9faf4fc7d7e896bc94f0409c20461101f5e720bebc05e2e739e8972cf93d,0x761965e921ebe11acf71d86c1856205c40dc5e9220660102f12eb1e1a84e7db120abd24145b1207c583ddc1eb60f1f0785857048c7108970382c837bd529690,0x85878781701c378a3d3598f147a1bc3a4c8d61c760383c1be6454521b5ee78b05c1142c783ab74170d2dc92596e0b8827158bea0823842e220862f49040fde82,0xc20549955043d9c01ca63dca3641118e2b05c419c5e9220c6105f082d80415c4ba17108c782f10532104f4b8901fd62f49104b217423d10fb701f3e03dec07b1,0xc1fee07872dc9359ee4b2dc362c4380ea44d44210e2de30420c020fe25a104f02e20f6107716e2046107317a4a0ff303c396e4873d897116e020de106b12c361,0x6216e2e492d3900e9710e6dcb7d21bc42cc563222d3910af08558170429cac10a357f2d1cf5df05e28109f1e884d8425c0e08498423c211600c17968414c8409,0xdc21e6bbe443bc21d610e75388718437c21b610d74bb4e4051cf1055df2840bcefcb0353de88698433c14f87477e5899cfa08658431d77c8086181c42fc21761,0x89d844dc2266044bc99485f422561127088918447c22236111708898110f022161110702116bbe4101d3629cad986d48acc8decfaee48881843fc358c887d843,0x8462c11f118708c19169ca045fc22f6117708b9aef9116f08b584459c22c62b1905ee490457c22b611577bee22a625a114f08a580d5308228e114315b4a113f0,0xe708f18477c223b611d7088e98473c239611c70d632238611bf08ddaef911b708d9846bd4e235611a708d18467d724820466c232e4204152c4141aae119308c7,0xed091b848cc2245e122b47c489c24460552b1920cf65d4bbe6d39121f090d8485c2426108b0241e120b06ad8481c0901847fc56d223f611f708f9847bc23d611,0x29f0e81d093ba3049cd689379dc11724a067b51177cc8677e5a049ac24ce12637b6b4892f8968496c24ae0357c209298493c0a124b09238490c247e048ec98c8,0x4de255605c5657f2d0254ef55a73724889680d630895184a7c11f129b094b8142526f44a3c22516128708941849fc5df3529c9b924e7aefcb1603512f4049ec8,0x54425b6b444b5cee1bc442c216ef6a59520a12d31eaefcb8c12cf20359c2096584b1c53d096184c27d04afc257640256e0716256612af0220e00e9f1b3208b3a,0xf4f12ff097d8110f08f4379674897b8778acafe5a45a7277c4bcc3192c5544235abce52af25025de0509758b2a6a4b40b825ce42025c6a98f76bf42b07112df,0x6fab98edc8997a5969c88459528426563789938171595ffa8bce4573f5fa3df96022646131f63c0d6b082636131714f42626130f097cfa098584c1d674884c0c,0x97d84abc24fe7712235b11cf08b18445c2176108f0bab12de492cf5592cde209a1b5a14a79915ee2015e8099f9063c5a07f44cec2013375a226667740889858,0x3d6c4e2c813876b52e2706177b7137f2137b7bc4ddc26e610847aa5472026de136b09b3810136309f135f026b617043789ab89647c4d4c269e04d2de809a3805,0x13bf09dd8421262a39409db84ecc09d7909d584e9c2746139f2139b09ad81333097f84b5c2566128309378489d1f11d308b38446c217e10930b89cb84e4cac4e,0x1c245611d708b58447c00e2e6c4bb521bc4ffc4b23e27f613f7027e6104fbc02e4b3dafc44fac227ce13e309ef84f6c27ae13d34b89e7909e5adc4f1c84f0def,0x12c288e0510d1f143f0a1d850dc2866050bc26b617142b0a13abf140e95ed229d8a1184141f238a0d95f5050a0b8504c47c503c9748a058501c280604d6c204a,0x115f9eab147747c51cc0a37851adac519d2e28c6428beb7145b214575e3228a6144f0084b81337098184b6c256e128b0939848bc8476c22de112308618425c85,0x3e4293614970a4995e4eb221364818291e10a45ad29a9148702906f4500c1bc51fc4b27592bf147b14d4a1307095d84a3c0919ad823be117308938431c21362d,0x78501c4b9ac964eb2299629a904cec261612df095f849dc246e0f112b086580ea337f5336ee4afc1756298e14c30a5f852ec296e14b30a57852ac294e0528c29,0x9e60de5a720a77a5825ed23b053ac8e2b408dccfb58498f52d2fc14e70bd014e3549be5d10520c35f8089af811e308bb8565613e88a6f814db029ae14d31b8a6,0xbf15950c8f38a918547c0a8d90a8b8544c8a5e4158d4b4d42a1e452920a858140b023ce117b0ac15071bc540c29fe053ed2cb4e4149d48a7b8a52559584fa0e2,0x5c9212c49d8aa190a9f854ec8072f6948182a6e10a99ad26e942a5e0542de835f89b190949848ec23d6117f0897801ea19b7d0de2a56259df15950c8a938c0a6,0x6bf113672b2e4921c378ab7a58ab58559c0ab1bd0557d2c48aad88fd7f2c071769c80a00c0d6f08555cce4bc4281e46f15534b0154f277e82e2a96154711f56,0x924b44de34548ac387dc560c2c101aee10abf99cc7828260de4b3be02af65afd157702e8048fc08f7858899a331e4b3d5603ab4e50b25a00c0d7300ab9ad097a,0x8ad3af694ec568c8567c2b362a4939f72caafc0565ca181af6015935a134ce01206f14cf0a4384dac2b1e3d158b57f2c4c3c258612970921847cc2306113754a,0x599c9b24379ac54bc282e04a6c248e11f708c3844ec1cf19cafc9677c0571cb5c4570c4d924b3d562acefa258adf856ec22b6e3d15b357e2b5ebd64758ad596b,0x360c215eb5a63cdf5f8a136f08989902496047ec2c44fc00e8b5592cef8af38578c0aefbd42bb605ebf259e9bc4a96915d7215d30ae791cf2f6948181afe10ae,0xf14ec7e5a2a3913d20c6715330a878538c291605c422bf158898b84b1c253e0493d1f047fc2316114308678427c7a2f68afd8d62bee378bb15f30fb8af785820,0x231e114708698341c2e6bcaaf2db4bb322c7616370b19858bc2c5616270b118587c2c360585c2c2642c1e160b0b038bf23e213e034dde8bd47220580c857fc26,0xe0b318597dac596d2e2cae0594c32c593c54721a6e057ac2b9615930abf855cc22aae10592c0b23b58b21958b1f84cfc263612e3096584a8c24f6125347c480c,0x31fa84e68b8847cb92452d738b4385a0c0b3f90b3d859dc88fd40d3708d477578a9b8523c0240e119302e1bc59cc0b37a5969c929808acaffd17166b47c599c2,0x2d46378db8b4f87dc5a6c812b3905c44b23e2d2e169302d1ef405a2c08825b2638a69ad171595f898f9024ae0482c2c452c1894824b3d37da8b9645a11864ba8,0xb5585a9c]) (by decide+kernel)
def stopd9_5:=stops 40 [0x2811fca05417fa07fd0a0bf17d1fc5f5417e4daa0bf08b8bf6c10bf0832e5fc81fc2482fc25c7f097085f840ab2fc216c97e13815ef86f08f8af08f8bf09a8bf,0x146a2fc265417e112a0bf5130bf40a0bf0c3505f8a505e8a505f82505e82505fd8505fb2505fca505f28185780505700505f005057a93a82fd4947f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1576 1451 [0x6f54014304bf63aca32e556e55ec5d410de8399901fbe628e490f99116912994acc873c5d5a8447c964b945eb5cf97f475abcf9e5170de0a06bf157cf553d25a,0xcfb112864af9a731a4d8901100366a8028620cf6580a005ac220de510aa20580366417cc165997e505c425f0e801b3237e61391d222b2bf4504abc4c5935e401,0xa18aa92e269ccf93867dd049006cc8050d0b4d3ead20c569617dfbee5f6806cc05156992cc3598b5cdbe654201fd93cce267473af9e8cf4e7cb3fb98923249,0x1e1a5fbf63ecefa21998cc41988eb377982a1e72b3af9deccdf9f9cc76897926244a992de63e6749c120aa011d8833defd4014300d990888e62214bcec660fd,0x7e6f02be71d1a9273c8212612016e150e57391259e9bc118e8016b201b32164b1a897a1073412f8744fe93d318584da6acbb802de3d0de50050c77ca47c5657e,0x819d4033b3b5fa1583893b318584da6acbb9bd449592401d77a253d14e9c26016ef7c4c592cef8038e8c319a1467ea819c1cca0b98f57b30809f449c92764565,0x6e3b07e4b2880eb905d6204e788e01e60d890dfad1994d65789041e80798401c7003663be51965128ad6814cde427cf3534744244075c0222f4129cf0de5fa10,0xe6245ce3660197953cf36611122145251c80e380b6907779b5277c8249e537952a56a95ea6a00e39033d154ef92f9e6f0071c057fddf3f3154afc561bc01c709,0x75dea05085398828e8db940a453895ee500e3a28977f3c963b0071c51dfac378038e1e794deb58fa1bc4627a98847347259a01c754407f3428cc044c73ce717,0x850c94f26f02ee41c4de93d64016f4b378205155337a4047315ee2015e84acd063c5ac7129e4405dcda8de97714f91750de1658036635885c9bca0b855616bf0,0x99e64cfc2aa4b0902b718920e273c9fd200b78107d85f42815b8a47c5657f2c353239a01b34b2fb3d108a09b31141744ed2ff8fb395998f34e622b2bf47872ff,0xa01fd888f25bf8c966b562e185108252df2c566b15515445008fdec457e503e2b258a37cb3de9346b2b9f3c580d9a5a04978aecdbe62c9fe448f9d3cc158f3e5,0xd085a86f25803ae0509df17553592e23be813d8bca7cbf62e8a8d62b2a2fbf612c5f839062f200c12d407159448412c1754e534840731cdcef9497358277ca4b,0xdfb1de9195241e56418cc7bb2600a189665398cc2fcb20c0748a29623586f0505516a08038e28efd72d77f58064b05007984a0a0bacde200c97ec01d70280301,0xcaf32becf31d8028696050befdaf6bdfb4545f6bdfb84fd34f34898cce674f954a1cd2e65bcb014302108160a1477c412838fb116e22d9cb0050c827808151eb,0x20191742044fc0cc961ed5a0420cc1624b3bf188f4070075cbbe4b1204439d4379e8285a0028f0141e1fd80286ef802de5b9cb413c040a8f1f620069c873008e,0x17a4a9949ea65f3499a7cd40f22e0aca0af35d992e2a96e7bc81a45c0a7b568030a094f0a2f510817d40715384c9667f34599014c6031b80aac553592e22d9ef,0xb8cc00ff0a10c3198062a9ac56835321999cd3e6ab320a9094c5c553592e2a8ec7fe4152e738598b87b07d6aa3a618cc831c6602f0b38c05571ac0a4b140d445,0x633a82e4180e23592e4b42a88ce7510889650df8e840673a884201c44b286f518673a8add665be331c1108d7158a009bd1851526504c66096a22595f]) (by decide+kernel)
def stopd9_6:=stops 40 [0x15a00f15ec0015ac0015f48017e03517e00817e02617e80017e00c17fb0017e00517a00517e08017a08017ec8017e1963f8e1dc70fe187b0c3f9e1f4f0fec07d,0x515a00515e08015a08015e02c15e00b15ec8015e98015e0053caf0cb0057800a329c70029c7002bc0062ac0062bc21c015600f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1958 941 [0xc441ee31d6a999c8c738d3e5583acce47e20adf84b87a4d86418e36b43f0118df1a74ab33291d88811ac118db67f30918d727fdf5ab3247e661221460b9f969f,0x323ed6863bcac646c322eb7408c89aa0c87859cc88642da84abf719072cd247e0885382e9f32c640dee31fe18fb21fa063dc31e6d3e463bcaf33987e65884411,0xc419531ee5b12329e463f23296194700ca1864fc864ec326e19330c97adf1e847e0885595b136e943987e65880bd63ee3fb71022192b438c93953cb0527c648c,0xec121450661d9962199300cc78662c08330e198363f3ee32fe56c4898fc8857942987a658cbd865ddee3f065cc32dec7e465ac32ce19630caf8656c32aeb626d,0x83f3619d1642c7d41987665aa9ac43dc672d50500c9584338e4338623fb048cdf866ec0fc4819b76b19b32b066bc3356119a70cd18667c3336119970a311a24,0xcbf8d1250c838d6281fd4484683d19accba7dd085981434161a072d1647e0d018067fc0cfd867dc33e6a833de19eb0cf38678c33be19db47c675c33a6f719cf,0x2c610bb16e2832887651c70243c687c3436a7cb9ac433a6199b0325e0b74284fa158342e1a137bc03d211df00c96201788cba442dc03975cd4966792339e1997,0xa0f217433ae199f0326601063bcac691c3486f796e81080468fc20d1d868dc8e8b7f7a1a3308d17921a2b5bc6238b12dfde0d138688d6e1d1c71e3ef56c606c2,0x3b619a30326e0b718e70ecd8e44082438d358b72580d3387620285a0434c6434be1a5b08bde34ae1a53438d15871ebde887181f08b3842fc5b8d278692d4f971,0x4102c0441d6c7280608d4f116f0861a1ede5cd60b8cef8669c0c9d81020ec730e34f6068ad6e0e84f8ec69dc34e6d8e5024204d8e469bc4383456a822d6102e3,0xe2908e2d18d4ed5208d498dc1a2710e0d2c8351e1a8b03a1581e350e1a836d5222dc2f92ea0891e1c69fd510d1781043c4c21d820cd5b61919830c9f817158ec,0x6643262f233e619bb0cc58651c687231d61d8a042102c1428c6e4416c520d37aa0d1983d6d738dcad8a43c5c58730a41f5cd60cd7b61919870ca1902e92b113,0x725d440b1a3b230991187078fb9e219f70cdf8663c329634b9159ac4230993de337290588d66b9ee25b85f00c4353e10550d4d8108b1a37008c183c6c352e1d8,0x116e18fa97d482e34061953028643c6b1108b73dc0711ac973dc0698c347e2dd06c3734f29c670c329e04190b2b0636dafc8845b8a408e344ebb9dfcc40c958a,0x19b49a6c8d538be23ccda4609c233e10d701e462e9926149394827f24b8c1aa317c7e3b04204032de98c462b22e79bea6b00cb7a40672c332605d0c898d63504,0xdb0a1ad70235a633791acf17c46b2c358ef71ac319bc8c158468c21b603c9c5d364c2914092fcb1aa30fed291211c11abf0a1abb02356e0411ab30d578f71aab,0x9c21be03cac5d564c29502421c925a06a8c5f1f88ce641b0b0360e1b030d7f86bec35ee1f701af30d778bbe50d758d5650d738da9d2444b0be086b8c0d6f811a,0x911b4f0da586d1c3686f71b3f0d9daf091b370d99b5691b2f0d959419876658d5187e240886c9dab4a06c8c363e1f701b1b0d8b8bc250d89840d8780d8c17846,0xdc436ee100db986dbc86dac36ce11f71b6314e306e11af087384a0cc3732cd8247f6e21b5f036b610dab857b8da98bc6460cc235610e301e5e2ead261483f33a,0xa70dd186e7c222c60ec236610eb01e662985232d40986a456c1287e5b80dcd86e5c7ba43726871b8f2a796371606b3c370e1b8317c1b2f0d7386dfc36f6d8246,0x11b70877940986a41f9704a1beb0df3bdc6f8c37bec9e46f6c37ae1bd30de786f2c378e961e6604cb82761940de18f71bbf232791bbb0ddb86ecc375e437561b,0x384e1c230383e1c1b21c170e098703c381611c0725a6483086011bb0879840f37144c294fe6199966cf23f34b901c030dff86fec0dfb86fccbdc6fbc64f2307e,0x2bb0391c530e27bdc712cb699d36446ec21e603cec5c0a4c294fe6199966d123fd3241c470e2190387e3dd00dc98438764386e3029438661c2f541af30e158be,0xcde41ca7039461c9f039361c9721c930e47bdc722c079f8b4e614a7f30cccb2bf901fed32390e1c83038fe01c7b038ee1c730e3781c6b0e338718c38be1c5b0e,0x88183d1c4f30651e6a32538e638730c5b8e5f82f92c72adee538e2186e6c5b8236060be872ec0396e47439661caf00e5589620c238471c21fe0f4313c4c293dc,0x86fbc36c611b530d618ce241cff0e7d84239ee1cf302c73bc8f678e758739c08838a7b94e39c61cdf16e39b60bf2c1cd700e6991d0e678732c4b116309611cb0,0xb1d2b20455c8447043996e3a4e1d230a16f90be3a3e1d1b19e48e8b91d0e898743c1ee20300e0442de9433e540919524742c3a0e1d0354960e45b3b91c4b0e03,0x75cc3ade2dc75ac17c72ac3acef71d6303abe481d5b083aae11d5320753c3a961d4719bc8ea191d9e3a7e1d3b7b88878aa048e558a71d370e998b71d2f05f964,0x764c3b1e960e65872bc0e4784713c38164373eda2441b0f206a9c5f06b9c6c762c3b0ef7db83b06058ebf91e875ec3aee25880c05811137a5279a128f354929c,0x8643b7e10edd8d8edb921db36d120281daf0ed581da70ed1bdc0767c3b3629d2075dc3a761d0f0e738613c301e11cf088b8da254191d598764bf2b4b9920ecb8,0x4fc3a261ceb0c298604c23a6111b243be61def0ef58779c399e1cb303926a71c530e0790dd1b68906cbc3bc61ddf0eedbdf6e3bae1dd303b9e140ee581dc703b,0x5024bf2aca3c1c97538e2b8704c0dd3b68906c4c6e129dfb8f138a71e231b4480f0f8963c362f83c2e1e1303c1e0782c3c0e1e030eff877ec3bee076cc0ebd87,0x1cb70393637091c5b0e0b846eac36e3c9e1e4b14e3c8e076cdb448f21878fc6e12359e1e3b0f1b8bfbf48881e330f17878ac083b660514e30ae11d7088f8da24,0x3cae1e5300ebf8750c3a2e1cef0c2d8605c23b611232439a6]) (by decide+kernel)
def stopd9_7:=stops 40 [0x615e28615a28615e08615a08615f60615e30b15ec8615e98615e006f0013e57d2005780d45784c802bc0102bc004495e02615e80015e18600af0060afd800af,0x128517b28517e0a517a0a517eca517ea623f9a78fe6d23fa978fe13e30afa430af19a8af09918579018578448c2bc64c2bd00c2bc30c615e60615fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1623 1733 [0x79dc3ce6961299b1e6f0f358ff1e671ef50050c2238081adc798d50476dc03cbe2f92d00a1af39c1a69fcb90796c5f25a1c1b00a186fcc375e1b6753852f8ec,0xe1d1b0e798050d79ce0d34fe5cfb1217c4735c39764383e01430dfb86ecc36d6a73fca1bcc5012f81e930f4781e8b0f43bdc2f83d061e7f03b3e29c079ec106e,0x36de01bb052f8ec163ee5f100f1791c58edf8d94e3d561ea716e3d46140b2be64b99ea6f2927f9528963d3ef700b5c08f4d87a5caa255078ac2876ec8760c3a8,0x8024b08220f5d8be23823d6e01bb01258f71dc30f598be4b1d4b0e7b8024b15f325ccf525e5383480ddbca907abc5f00c02470393e024b0e37870bc0dfd86edc,0x992e67a92f29c1a579520e518d8e39870cc0dff86eec36e601d314e66015384be207a3c87b3ca9d0f658040c03a61dab08024dc3d8e2583a63d863dc1ea30f5f,0x3ba49f54a1b935392d03b962f8ea7bdc595d3254cf3378c93fc9947a1d894e3dce1ee316e5f07b7d2c7b6c3daef71211c43da601d30a2faf7078cd50771c08af,0xe3aae116574c8f33bc802b644b1eef2c73dcb740f6987adc0f078773c0ea98748c209ff03d581a5c0b56160e1b86efc86d5c525999ce1edc7bac7b85f1d9f6e5,0x6cc8d33b482aa01718729c38fe1686f0c02b606d6c4b32dd03dd61f070ba7047c0d50be3b560cba47bfc4b40dcd87bec7b94e3dee0441e97008184056c3de60b,0xf05f1f130203ca610f098774c3e1e09d24963abe439fe06f19c1a4f26447c2c0388600c0353002861c3f0e0186ddc86d7c473009dc027b83d36aa1d5b039f645,0x317d08fb8e5580143002b60140c5f963fb7052a823cae10785c3bae1d63080286bc249fe44e3805960050c3e4629c7c7c17c963e36f73dd03dd629c7c5c281e8,0x70faf91e87d6c3eae001a74ba9e883ace1f530e558083c0fa787d2c81f470a11f430f9f8014b0f9d91ecf1f370f9980069c57c7cbc3e562dc7c9c3b9620521ea,0x7c23f3640fcb87e4c3f1e00c8c3f1647b3c7e1c3f0601a70041e2be3efe1f7b16e3eee1dcb258fb99118ca10018c196c96e3ede1f6b0a024ec3b1f670fb18032,0x87f4c3f9e961e00adadc1fcb207f1c00a587f0c8f43f7e1fbb08069c0d4f49e8f9657c7edc3f662dc7ebc3b0083c8f70742c034e031b03f5607e9c903f46107e,0x400e0800c87ffc903ff60f1ff7243fe6b70140ff787fac0ff387f8c034e01fdf0fed8afa107eec3f061f570f998ac99066d88503807af034f9d82d781f3c0feb,0xb725902782fbb0812c408e0810c101f880ec406e20331017880ac0ff981fbf0fc387d6c3e6e2ae6409af90138808c403e201b002b6b7201710098200f0a200b0,0xec03f861f8b0faf87cec554c7d29103b881cc57c81bc0ff98206b10339d802b6b7013f0882063102f8816c083fe605023e3f9110a0b02d9801a7102b8af90298,0xc413e01a70ec826c6e0fef8af8104b820ec10498823d2c3c0143012f8822c00d3aa011d8447809fadc821d5008ec3fee020833b196011daef93505f76103f881,0x8dc7ffc1e57c82fc41762dc02a70a0052d1d493d1e4b20b700d3802d77b810599105790240840b61ffb21fc70fc787d8c3e7e023b0ddd3e3c88082ac414e0828,0xf5801a70049d8834c4b00a9c0054e20cf007b6104420cb3b0018c090638055c07b60069c400620c33b258fc987d0c01eda3992ed9015720beec13450ec6d902f,0xf2e01a700a5a37927a3c01a715f20e710718b725906f8f77620006308d14ed00d382063542007028e24bb24dd1e211ea301539d8414e20db5baf906baa5b9b8f,0xc83dc3b1f9f080a5a349144b20f300d3b1cb73dd041d620c704086200f0fe587e6c3ed61f4700f6606af1a41de0069c3b1fdf6e524baf94f6e10758504016763,0x8ed75cd7d00286027700800d39041661423f461f4b15f8ce447a0056d6e2083bc8841c4fafa01a709081aa3b1feb065b241fe2596e15f20fb00a20af009f86d,0xb87eac034e049e38e0476211f15f211b0ec96422e01a707b81659541083bc57d10898052c080d390414e1d9087810207b02408e2013108582319258fd387d3c8,0xfc592e884fd0e8d7df158051e0484ec821371099bbe0a1684109781e1edc970444256258acd7df420c7d421270826b4424625d5f7d029541207f009f8204b100,0x8153245528b70283c00d6610847aef4f9735802b6110998b74ad09f42477c851def107aef92ea23d40e84225d4ef8e55aa0bc14418bdc590a1b5f7c146b106a0,0xc47df0e544c53317496e42e6216f53e5c850c00ad84426e045642d6f7ab7410b384216310af85022215b090ab9221530c6238b2dc0853c4296b70e28eaa0a1f7,0x56c0b909d9ffa44390cb821535b8383b21933ff0218f10e10a988a24b70be4188849c3b1ff90e43162dc9753be3b11610c38218310bf9042f621774390a9963,0xb40e22ffc29e69f13cc5b30f6f2e6b0]) (by decide+kernel)
def stopd9_8:=stops 40 [0x2045fb22c4fd24c4fa6d44fa6205fa04c4fa6305fa6145e824c5e824c5fb24c4f8a58fe39a3f9578fe587fa528bf95a8bf9440bf9530bf4128bf9460bfd928bf,0x321c72bc29c6f6414e57b20a72fd92e27d93627c4f47f6427a5fb20eb2fc24c7f641265fb212d2fd9102fcffc7f642f65fb2305fb2145eb2045eb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1394 991 [0xdd6933cccacf64ae9b920fae6b38f933c9212f06e21d81e28116b9894721a33a10a7887154f5dd2101e77c867dcc4881643368c215719e4942f8ac764b20c271,0xa711c7c8688e429e08a9f4423be0b92d10b184a6c51ea340674320b11acd73dc486ac0434e0590af84a5c53bf511ee6b9ac2f906138a1635167b210c7aa10ad9,0x1ae2b05e5c96811b5041f270e6d810b2e22396930cd7566b105201a826e326f13ae5a8c5cf55154379ace4a41058f97359c64d40711ac973dc861c42ce2dd5a8,0xc710e1a5a3dea77c4435e11bea4ba3be222b040437ed7121bb10db81f2f0e718102e06f0a857a75e5d44240810d98521f2b039be16255610afceb877c96435e1,0xe702255e4af4eba1f095fc21ef75334f3de3b021b70284f88ac87ac43ce9735aefa21e3025a6f49628f990efb1e43b69710d704875c1bc874dac873c43969721,0x412223110f875c873c87cdc0e758589598886c442ea79ef2dc086ec2b22131bd4cba0883c24416972207080880d1843fe21fb08210fb887cc0b40439643e661c,0x605cd7ae11258891d51091219043ee11621d594447ee4241d0ac5fc88ec446ed7088cc8874c87cec0e778a7895b859cb48ec1721bf23592fae11178222b11138,0xb88d929e0435e05c97225f2044896dae73cf722570a22071129847d0c39ee0de25860b2e8d5275cd62449e06a11018510eb87cfc873cc09458389cec8ecde436,0x1e425a61f4f21cff08a2262526f46b10893d543e96073ec2c4b3c207cba4d644c635e4e72e44ae222b11058876c3e8e42bf3adcd3c5672723bc898c4b9adc90f,0x13fb5a056217a01d1c089ec44ee57eae4497443961f570e87aa24afceb10847aee889cc2a5a444de444d6a7dbb244ced61cdccb444c60506b88088cc2088bc44,0x2af256098f17915588a9c3ac226712e439e1f5b0e898eae44b5c4546229f22dc7645363de452e22930ac4074708a3c88a2dbd4a109f1598f111438eae4122831,0x116db5a402f0737a9197121d30faf8745c757225b641bd4eb1444cedf6422d72116e116988b3def22cb116388b0c813d72566b31e115f88aec456edea48acc82,0xb1d04917b8dca452015d5c8845e6a80e21b9491438d7443ae1f630e8d80319c48bbc45d6d68158b9e9403a391739deae489ec1bc553d7712dc7645c6399922df,0x6a0a4456eeae48a2c8226b02c876c3ed61d23462b4456b4117f903531e4b38e9227b1ef57220481881f670e8f8154d6ad024b8c178ecd64b20c27146a123b22f,0x9ca8e6825cdea71d113788c7c4636a9aea6f521bc8c5c0457631c14092c472dea6b2590613a226b3bc23130e3d16e88c3c46162307118185f57228472922be3a,0x3649259b9488e4666a9acf710bc09d119788cac083adc9ad08dea4551d92c08bfc119388c8c8048bccbab922bf1147b7a942358ac89bc43be1f6f0e938eae44b,0xd2f2c14468e2343235881116d9116188a4c44e621e30fb9874ac0975918e211b948aa3b259ac8cfc7572245fe163eb561bcdca5113988cec466e35822b118e0a,0xab54f4146c926ba88efd442a92c4811088d1c20d5119788c1d8fb8648b2dacd9265ad924efa234302e7e47258a4e64656c791818503b22f706f22df0916388a5,0x7b89187af79107e0917d8c2e48b8c5ef2116988a6defad16e3f30b912f305bda457a75cb364925919bb5ac2a6a73d5ed288c6c461627e152459e3df5cb36491c,0x8cec096e88c7c462627deb245ae37f91efd4f441feb1cab6cb281051ad]) (by decide+kernel)
def stopd9_9:=stops 40 [0xc5447f1cf1fcacc7f09f2c4fd22c4fea2c4f84c9627c8162fc224b13e80b13e60b17e28b17a08b17a08b17f60b13ec87f0b51fc2d4b17e24a3f892962fcac47f,0x2145c821092fc4dc7f8c3fc6045f821ab2ff00fed07f0d31fc106997e907f4808bfb0b89fb040bfb060bfb028bd0560bd0560bf0bd1b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1609 1001 [0x5b2129e4b2357277eff291ac5646a611f7b0e99877897b825eff24b8afceb40182091a7851887791a5811bfc9ad0234032aa910c107ddc3a5e042b7e857acd71,0xbc237b11bb8de23efe1d370066f3215de2bd3ae58207789125a1123730469e7fc8dbc46d601446cea8808d2c3bf5cb46b1782223be6bdfe51df0408d8c46be23,0x718438ee7a65a103f3679056eb21bec86be7a4d9e472ac6eb20a148140cb07799141ac379df2591b188e4c471e238b061d2ef3be4b023872564706de6408dfc3,0x11e1877a0239f21f830e9d8425f615e943eb2df23bf11dda9e7bc76223771c048aa27ea2b23b711d9b592e9011d785091d583791d38144746239f2239b11cb8d,0x88fcc6fb244ce154b73de3bc5ffc11bd88d9c8e02408fbc47d608f9c47c6564ba23df6b178847b6e02448f5c47a629e223cf0ef04e7a48f2dad0bd14f47023c7,0x847e2c3a861de2606a78701273923b05c8dfc7013525f5a24130481e129e1205b809240704806d62f29f2f23ff11fd87584746226712e3f0e1d3f0ef12ff11fb,0xc475611f8f0ea396f5257789cf49219b5ae865091c1090bc48567791e383783b52df2427121181ce8e4766f3246ae1de6b8ac907c4836d62482ed62fa8d511d3,0xea7837898984914c489e244b1ee4beb4488e4089221b59cf11c90fc288f4c487611f930ea58b7644c3c173a955649ad4eb35c4dea4414b5a090dc80714088f3,0x623db091d78226b08b1f9b0ea9842bf3c9c89ace824a792ce4e48f1c494bbc47b09226b0aa96f4f163bc553999e4e558288d8c469e25bbd08122b9223d721f97,0x2358e824919c6693525f59c14af7138293a0924632012437237f0521ad0fcf8755c1bc4c7c8e824917d8f53dc3791b9814741248b6c725d028915c487e050481,0xd631be4ac748091fc6be86491ed53dcdf24d6743248ee40a1048e61051d1207891bc23f4e1d5f2df24aef0705cc6245ac378a3888705287e8c3ab61de2646a79,0x75cc24b3589958de504922c08248724472e43f66075bc2c4c9c69cc071d92c920c210acd72e4b408da820fd7875ac20b2e98335d58881120b9120988f7c3f561,0x4f88ac92dc49669735a092bc824ab02494ed7124a3124fba4937899782cb8b0cebcb2dc7e49363dc762248312e281c4456080925dae8924c491e239b21fb773c,0x934d8f0928def2dc0924c2b24cf1c1ccba24cb01263a5d18f024c30b5c4301c24bf125d95c5a0239f21fbb0ebbaa24b0ceb98f108f5dc1c249f7bcb70248f028,0x7e058aa7aee0f5159279893bdae49d6111d390fe181d7f00e266e161253ba292dc17249723592fae49ce024e308249be24db0eb91d190fdf81d7b0b1333126b8,0xe3126388ebc3f962d24af16e2b39d93b49365924bf1e98f0248302e4b927daa0926188eac23f8e070760c2dd1092add4c9acc9bc921c0b9af5e3120493dce849,0x878109f80e4e2e4942c4a0e250319f358925927f848eec76b2ee3f9e0f1d8f0d0d8203938b924ff2b48093ec049d605892738932c265524936248b1aea4bf724,0x35119f4880a758914477e21ef03fa6cf8ec98687c312ef4e2e480a7589a0e55929583c4e2e55aa9ac97ed6455b929383c25237bc947d3f88946c4a2e25130212,0xd4906493fcac553592e203cf7a36c9104832717249fe568956c12ab8954c4a9e0952d9f57c5ca0951dad4b92a1855b929fb3e87e4a76253704a66252f09a5bd4,0x8f0c44ee21f310a587f6d6c766c34462589a5813470babf0e5214080e241b64824b822b25671b649ae5a00c25630253c255f6d935100e0bc4207f5c3b2e11b64,0xa17a04da920492f250310622dc03fde4af644aee48092fc478e227b10fb8853c3fbe0f1d9f0d1385c9735823b05c964ae6564adeb64ad6973592c760182125d8,0xc9897ac87fc3fce1da70ac4d5c703221e7bc4963c8054b9c0cb06235c0447102258b12c38487ec3fc61da308e0651ac0941cac7de0b25835444afe1ec2447560,0x1e590ff7876bc08d731e4a16147bc0fa8ad09f0d64b4e25a34ba11ace264573c1feb078ed591d713224b1dab35c964b3ed623b2592cd8965c2b139e8f19c0c92,0x11096cc2844257f089af5c854c3fe6763b661a2b0c4d84d6c4abe250f2b25af02e9f25ab0a5d280c1058901]) (by decide+kernel)
def stopd9_10:=stops 40 [0x80bd6808bd0568bd041a65ea4045e8227f2f412e2fdb022fc104f97f48117e083acbf0440bb041125e82985ea0045e861822f410bf97a2f608bd0460bdd808bd,0x30bd0c3145e8bd8a2f45182f46947f9c3f9118fe2423f825c5eb6045e8209f2f69022f4107597a08817208424bd0426e5ec6045e824012f410d597a0a06cbd05,21]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 1492 1675 [0x92e98973cac972c8971d510498623cf11438880c42b61ffb078edd8a2e4b92e18f796e12df805c96ec4b6e566b110c40b89f135eb90ab87fdcec76dc513e0bab,0x2fda5c553582e0fff876fd5097dc4be65681097bc22142b7ad0bd5bfbc1b39097928994b92f58564bce2dc978c4bbe4f8225c976d50975c0815bb42f56fef097,0xcb73de82617226130930793e94beb0982ced1303806fc235884b0676ac980c4bfe4f847a6d6440e97215f10019d8ee18b9736ca401bf12b18945cae304f796e1,0xe2c475c8f5c8802c3b9606ce431e4a3613de5b8ac98bc00df898ac4c4e97358a0067c08a0d72e42c62007078ee38a00cf84f9ef2dc26234600cf8987c4c3656a,0x6a17a146036b89792a5883045513e2b02643465bf7931f8263b13198981c4bde10824c711ed88a2c441621671007adc773c507bf03698427c158b931b8098cd2,0xd731e4aa6147bcb71884fc6132d95932b8994d2f6cf793278045d2109f20c41bc5ad2ba82082264b1323b591078804c8774c0b8a35812a795881305896cc088e,0x125c7541259b12c784f7828562266f1335954257712b5ad88114b86dfde13338998ca1dad95ffceba01f6c1e12ab87f44cbe04220c10589011ef9100b8775c08,0x5bd6e1c0932dac6dfdf0ed64a3fe9d6b1e0fbe40e4ab6252b4b0f42268b04d0e0b71544fd4564d06267f133d899ddaea09327aa5b2673131da5c984c0885627c,0xcb89a7c4d3626972b55007acb1e40361de7053c9a5c4b93498f796e0b93478052700f5802132b4132f8263f04c6e2617080972c4396e7b92d5b5af7db812bd89,0xc9b3c89b2d6e4d8e126c37bc9afc4d7626b713599a7926af089aac4d4e09a8c224a1e1269f010989a6c49a623f3114f8885c42de201f67c77ac3496c99b57200,0xc138389a7c4d3656047d6270312e2a96e7bc32e6137f89bec20109900cb89a7c4d365689bdc137989bbc4dd609b9d9f564dc60197136f89b6c4dae22af1369a5,0x711fb88a8c44362173101383c77cc349e0057c4e0e09c8d2e4e3e271b04e2ef796e04078057c00cb95824e2604270f0d444e1617a44abe440461def09aa90084,0x8e3de5b84b7e172743139f95939dad939ba5c9ccc7bcb7109f09cbc0824db11fd88a9c443e21771015ad8efb8694d97369e46a645d593959139392001db0824d,0xf26a3297276b0ac9d9c5b93b189d7def10c152e4eb61584bae050bd5bfbc25e4eae27532b274f2274b544126f88ffc4556222310bd880bc1e3bf61a570b92e4e,0xc889d2e42fe203700ab8780c34b6c79b47200df89c2c4d4e56618213bfbde5b84bf697080cc3bfe01277b13bb95fbd0b09dcc8113b781592bf90bd5b88349212,0x7e3de5b84c46019f13d989ebcad5d5002ae5ef27ab04f4e44f4644f3e279b04e664a5f584f2e144f2601bf46084ede11278f13c588fac455e09e1c4f060900da,0x89b8cac4f8b93e39209f0c12e8588eb92039101f8782c0d14863c9aac27bcb71593df801bf13dd89edd2e6b1400cf81141ae5c860c40760f1e070d2f8019f003,0x593cb902e4b6642f56fef05c25e4dce19727df16e2b27db13eb89f4def27cf04f96413e189e4c13b992272f049c6240b115b888ac430e20435b8f078698c1387,0x59ef2dc171593ff89fec4fee975621003ce3de4fe644fde971727eb209ccc958208204fce090966a427e30481ed6445e0811c03ce1e132172713137595d41551,0x2ef7d4109fbc81281313e589e8c8f7a159407913a589cdcb5c8b1c2adfde14058a01d2e32d24e4e26f322803541797178f563ae48261204b0f0b8170c793779,0x4105bf10278787d53d0057c02df93e284a00c4fe609f3c24f8e09e9dac5fbd13a789ced0fac24e71165aa30ecac939589bdd8f422827050460b715940f8a06c5,0x2c3272dfcb284732922e9fa9ac509f001eb54d7358aca10c00f5825a7d63eb35003b64f80af90507e283b6b004cc506e055b94199d83f282f24141593273eab0,0xad6142f8a16c108e285714298155cac5ea0a340067c6bd720570f138b7b21200cf844235ad743b259b8225512112d785d59af5c862c40a6763c461a6b14278a1,0x302c548033e115c866beb14419ad040be078bc2d8b925c435c57ac50b50c11178bb18763265e20ffc56ec4409ac4863c40b643c561a6f00ba7c11af5c46eedff,0x3586a1040c61e3]) (by decide+kernel)
def stopd9_11:=stops 40 [0xec982feb0ff58c17e56a3fec12d2fc7547f4031fe0747f14b8bd6c28bd1413e5ed2145e8a0eb2f4d2c517a34a28bd51f145ece145e9118a2f4484517a283acbf,0xbdea2fc5ec817e7de3f9f68fe6863fa058fe8123f985c5fb6305f98d45f84c982fc4b4c17e32a60bf2b71fc3647f0d9305faa0982fe10ff08c17e3b23f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1296 2584 [0x5ff87e925b78ba001eb42709a7c71c4d015f23deb0b2e5055b95d857fe541450dc22e280668b92de284e1400ed8015f02654f8815b318696a0824e6b02a3bff1,0x431da2a30e2886140ffcb7762211ad6ba1d8ffcdc402e6bd770a60c9774b4f133eff69143737fec50bd185c48ba7f1e1a84413349c96f142b003d611acd710ec,0x8ffcb517b4cf4c1934b4a017d6208856e350be9172797116fecd657fe88305105494a48b144b28c97d62aa6b134019f09af5e0b9a564b78a239000cfb58a1168,0x1358aca4bcb13e93268147e4eb142ffc0714770c6205ca5bfbd60c988172af7236effcf6a1c51cc825f5c5141125523084e3e9a9162e0b5c47fe3b35cbfbd71d,0x7d6208e2b1d92cd271050b9ae6b258ed5d44f809af5dd498665dd453cdc8b92caac106b35cd13e43335148887b6f07004cc17583f2dca4bab4f88805e84f8088,0x5952110ce09bafcd5aa9acd701530a025f143c29fe5016320fd30df95089bc802a621c945473cec8e97d804ae281f25826556204682431350ca561f8eb7a90cd,0x73008fc5735650a047e3d804ae2a30c40db3029307cde95682eb52e5156e5025721ffb401fae03ebd8052649dcb6b2441204ae2a79e86408fc1e87c308c01499,0x7cd5804f6017801ee409e660f4f3965004f61592e088a007b8027b1ae5a10201c46e8799916cd69293a2b154d66b880f0ff1102bb8860f8108012700e5003dc5,0x5caaa3b25822a8059e41d322b11b953659f97225f098ca4deb89ed243f7c2e1fae2856fe59402cf2b359ae205c142972e80a9ab690fdb07e98307decda82e499,0xbd6e74c7135f4a026f07f3803fc221fe5482a3705ef5b9731acd772203f8cdf89ae238a13003fc07b3563188550ff1012708e08025f1a2259fcd595145d05d6a,0x437282e1ae2adca8f646c393d9bc41fde1c704111ac867505366ac11a091e4d852081fd66ff9e24b1dab292e4b2eb11d92ca01378442201fe289cf4713c64a4,0x67e7a0ff0dc17f62b25cbac4b5043fc370b182b04892148d91287deb8027e01030ba158dffb37a0084b1ccd9f1ea214623fc049c239a2a96e1fe09dccdca1fe2,0x4a0bd441a75dba91404be3fcf66f0ff320725995cc507f828562f7ae22098cd08b48888085307a4cc054c2500c17d6efcc8d3664808210b101d1c5c0213c933,0xe07e61885492dd8a107268400adc85ca7f3ad012f8ff00adc07fb841cf7299eb47f812f842439823f24380e10ae16e6e739621fe015b8a1bfb15fbd6012f953,0xad03883f0762a96561ffe045a10aa21d22b0447f0e2a8e03fed6e0e4b9ac565a96e4b2bb139e02f2d3d5a19281fcb25cd65b8afd92eee5a01c117965eaea0807,0x2a08208b25d4766b1a8aa5b8126a98aa3b1586b781a890a1b319ac77ee0aa985e0886242018]) (by decide+kernel)
def stopd9_12:=stops 40 [0xd02e27d03627f70fe803acbfa83fa012d2fd0102fc2947f2271fc30c817e68a3f9188ff307f40d1fcb747f17f205f9f88fe5863f9568fea723fa9b8ff485ecbf,0x1008ff484b4bf20b8bf6c40bf2df1fc225713e11240bf14d1fc75c7f2351fc54c7f0eb985f896cc2fc84c2fcae47f1fd1fd03c7f2331f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 1210 1025 [0x56c16dc527c130f0a86c4b420bcd4f8092f183c1f88f73596e2b2a1715098979627d2d60bcd25a7c04977c1fee6b386907e2b156314e2a452c4f8d443b358ac1,0x5a9f7055bc2f0446b06a0fc40544625ca8bc93e825e72b35adb247e545640ab183d02abec724aa5a7c1012a27544f836e8d67b8a30a88c543e1588a17a11f885,0x44beea822b2a43151f897d72d540717951da5c4b707e546e1592e546625f30905b87a7d53d4af5a25ef00622a2716e068253c92f02a2302e7613512125eb06b3,0xa428c340a91c5476154d62b29e451881a82882fc23d5646b565044097ec0a20bb03d4e162aee150c40bd497d6908d60a35a91ea30ace7254866beb11a82548e1,0x158f0bddfa6a222531634eb70a4d743f454c6a96e54be258815b722a5b2ce65152b8dfa517d4f89ac05e54a6a7e5524bfe4f80ac58409ac56549e2a4b12f2c4f,0x121fbac922570418e347adc2ea1539bb2904973b0911ceca4a79f1a573f7f2a6f15358041013bc91d9d5c9533b7e9ce64980c9f090edac894c41861eb300c638,0x38832cec7aec353618cb0acbbc693ee796904caa5c55262a8f1545a5954393e55060588423dc833b0927051a8a9fc54f64153b92010981de349533bb292a535a,0xabc093058ab0c23dc4557e3c692abb0ec9c42ab7055669710aabc3e348812a771af9690aaacee595538a9cc55462a9f154dbc69053e20e5a424436b225b4b90d,0xe561223b5912fb5c86ac419e11ebf0d4f84407de349f520abdaa42aeb3b455ce0ab8c55bef1a4a9cc55b64f956b856dc55a62acf1565a595638b73dcdaa4430a,0x978c8adf81027761225b9ba4957db588255de482ab322a7b4b9bc984c54d677ba4a2af76b9bc56ec0811a5c42af322aef6b83b5489acd71d9541bc6949fa84c1,0x626a7a261f5411595878ac2c4bebcb5512108e79e2c9583b4791261b16e0fcac0c2b04abfdae41a61ec7462f7479a8ac4abcc556e454feec244985c54de77ba4,0x89729a4e79e349a56262b071af6f40b8ac031236a20836c3d9e135d58815adf8e8d4b9e91258ec45636a84c460110835c3d960c715c32be7a496562ed7143545,0x2adcacacec1f9593920ac8c8577de9bc40cc4b958f84fa244b7732106f81edb7b8f6baa7a27d4608ac10d27108d7475608861a2359ae7b938a10ad1d64a1ed30,0x9656861205c4913c241c607b8c2c576c27c10334b92d024b17959fa5cde4c56487b7c27cee645656762b3712f2c4fa2b337732bdc0acbc26f262727c912ddcc8,0xe20eb08ad1c08159f8acbc765252c98f02b4302e4b95a78f71d88ad0c237d49749f144c5e5648a6410739d8f73912c577c6f103707c4a7cad2c0b2b4709fa8ec,0xd8c28ddea71e56b61015af81725c12577149222b5b541122631077b9e3dd647104e326a0b92cad5dac5131b87dc457ed8f2b4f15a58acccecad4dac098cc048a,0x9bce6271d08471927b8093828a9fc4f9e263f11838b7146f5938f359ee75924af628e4962b3b292b7315b78adad505c9654f60d3b2927cb131d88c0c5b95b38a,0x2b83217b922fbb99055b856fe1d83f2b7b2415bb90b47bd13989453660de846b8ad731248beee6483cc3dde05e]) (by decide+kernel)
def stopd9_13:=stops 37 [0xfe92e27e93627c6347f3471fc6a47f3511fd4ec7f2d51fc8747f4131fd0447f5da89f6da89f0ebd45f8cf8fe80e3faa28fe5063f84cae27c2c47f4051fd50c7f,0x16d8fe2723fc0f8fe12a3f91d8fe4523f9a48fea3a3f8568fe4723f84fae27c87c7f2bb1fcb5c7f1651]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 1151 2785 [0x62b359cf3177265151c80f3b24944b168f1bd0b4585c294dae0b8e4235c019f0ac72a490fc967dd00cf94335d58a5a0503f4cf5cde9020099845006ac2b35e5a,0xf35ab40874cf58b00c422cb8acd72d14503873cf58ba96e0fca2358adca95524e49353d25c1c35a0453420e9988a3595116ab080d3c72dcbee53dc105d003ce1,0xd131b7111db34756e05c60a30e2d9601d012cc761cf69740184e23592e7b947624b048518f05eb1582e6c9534e4d2165c960b5785c0a576b4090311534e4d218,0xf12caac023b0bc073064d3da6d83f049735d4023b14af8acd72d0892c1784e60c9a7b4db9735807d600f0c207e25c566b00f0d2cd6840b8c22d9e40185014c5a,0x6b0127dee01f985e082170503ae1d08f77f982e211ac576c5eadc7e082385d0207e41516c1c9d2c4211fdc7f9826a4826b07e525d584e8125c3f1020866fc071,0x82aae9596c88412c20e6b5651020312410f7957a5d591aba4565b2843d160e0b83f2dca4b8ac46f358a06a80c49d62cf7957a4430de525c566b9680312167bc8,0xe0e013b837975801a98f668520762031e51c3e65619173f0a027701a9829bc413c09444b04110079c2c5c566b75a44aba4079d96c88b92ca6f0297dac172c2c1,0xb8ca9d70fb95925da9013302adc28ec1f944075c28416c4b9457baeac75e404cd584e5f200eb8417c061fb1c9742015b809304f9944f5813b80d4c015b8414d0,0xac56edcaace732905c105b4b92c0a676ba046b06088ad273390410674be386bab01780e038e32e75c4fc9596508418c0099801c71497159af2d1404cc026380e,0x5a0020f03fa885dac020de01499cb9bc4566b121a437997227dcac932f2c1402056e33275a3f2565902cb08056ec7e380a66b34c3797dcb504767b82263c58b9,0xb74f988d7158837a5c96810d4d714054e1f8810734b8a2dd4335d588d2689684ae638f4b9cb88099a0e60e43c86f33275e5cfc9596503f004cc5b8bd92e2b35e,0xe656190031b03f10bbf8420c4b8aea6b96802771ee9f325c87158841ea80cb9d747d4ac524b176b0a02770fc17671bc41ec084ba086942088fe1c5d8c083b807,0x335889016b87e0aa6b56bbe9132d3d64b116ccee78f4998a599c2cc1212403bf197253c3ea56293583f06a5b8bd92e2b35cb408208f3140907202538ca9d78f3,0x855c3815b8cd9d67d4ac3280b2c3f280bbf8960bbd80adc63a1690220a33282840424a13e65609b74a1f5ab111fc38bbb810875ba1083014978e8128c4016b84,0x409ee08a07f5041055992e540829005b]) (by decide+kernel)
def stop_d_9:=(((stopd9_0++(stopd9_1++stopd9_2))++((stopd9_3++stopd9_4)++(stopd9_5++stopd9_6)))++((stopd9_7++(stopd9_8++stopd9_9))++((stopd9_10++stopd9_11)++(stopd9_12++stopd9_13))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA stopl9_0 (LA stopl9_1 stopl9_2)) (LA (LA stopl9_3 stopl9_4) (LA stopl9_5 stopl9_6))) (LA (LA stopl9_7 (LA stopl9_8 stopl9_9)) (LA (LA stopl9_10 stopl9_11) (LA stopl9_12 stopl9_13))))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:557=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 37 [0xfc2247f983fa01fc30c7f17f1fc5ec7f303fec1fc50fa287f043e821fec0fe587f643fa61fe50fe306f0037801fd40fe107f103f9a1fd50fe1763fc41fc2147f,0x2e1fdb0fe13e3fd21fc3ac7fd43f84c8fe25a3f901]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=557) (nx:=stop_x_9) (stoph 2000 317 [0x428fca0b87d494fb9953e6bd7f6efdfb3224a78c94be7a9a7c11ec44bd9df04a8c3114514f7ec450a6748da6aca9f3d9ecf79154b7963f0f60b9ecc592fb569f,0xec173da3525a4d9e6ad3f535eb8ee59acd71d92ca75c9a3254febebf619d250a734cb288ec941f96e0bfb0e292a7c35c42bb3564d66b8efd9fb269c94456432e,0x87b3daad222dc1fa4624a14f7ec515249f609f2d9ce58b942fb0a97b07d8c6204451453dfbf6864fbf68a95c94be69f899850becf7ed2d912af61c1253ea47e1,0x22fbf7eedfdfbf62ebb354e63e77f3e7990325f7ed799f6bd895c96dc7e5f7ed1fcd4492fb4f96366517047b4290a05efd82bda45f7efd82e5549a5f22933a19,0xfbf6dfc95157392a28ffd89066bd88b0f329ec58e517dfb1f641c953e5f6bda2fbf7efdafb25f7ed5a93398bbdcf067e3323249a9285f61508844a02fbf68bed,0x4cb7a24a3533efda1b895ec2a7c7f6e0286a8a2510bdfb3be97b45f7efdfb4db364667e62e4b498521ecf6e5c8aa5b83f4cb36367dae999ec13e533e658b947d,0x493164df93c65019f615f99f617dbdd3efd8fdaa90143e12540a0a3ee351225b71f6869647ebdbd33eedfdfb950fd9e91e492f9ccce76665cf3e76e45c95d26d,0x3532e2b9296cc17f62289f1fdbfb0becf7efd9ecf7efdc1cfb66e9491f36e5ac9b12794a0928a495c99f617d9efdfb3d9efdfb5d9b0cf1e79735f33fd9a28a4a,0x259437975c4bee3b94d9bacc37935216732e1fb3af2c1f96e1ec17289f2c6f222d4288a97b12f6eccfbb7f7ee54f0c8fc7526be645c9192149252cdb9972774a,0x49ecd649b242d3ee2a91119913e52139f643f2522693d85d709c8926335d9c1b30b3b79efcca2986e4bb988e4e3941675a8725408964293be4b2cb9be41929df,0x63e76f323992ee4352640911e9114c662aa5bcb1f811f27b8da4f71dca0125a89fd6af4cb96249e6833183a4a91104af63f285455ec23e52942442c313134869,0xba4ad9be93ab3f72624ca9379c732e864a5b3aeb64851f911c87b05ca27f139aa40a175cd1277e585d6166693be4b2c8f23ecef92ca47b2524390bec339eb97a,0xcf73dca0b6e3f0f60b88a94cc66cb3779cbcefe76fcf323a4a1934e49365369155959a53ebacaa73efdb032acb39c8890fcc9ee59711f893dca1bcbaf2fefd39,0x96e0b949de7da7ca17d8541505f7ed17da259a459b1ce5e7533c99f8cedc8c929e4ba93b245e6792fbf617d8548b2eca0a14285452dd144556542e513f2a489e,0xe79f3e19ffcc939129e4c29356507911f616dc1728af3a027da7c35f5854852f65bfb05c499cf329f35ebf5cc899764ec971265c9fb22f3ccac32d049524941f,0x4a0b3a48fc4f9ec87982fed929f6e14ab35eb94ae24b707e09f9ea4d66b8eca2e5a93c4b5cc4d7ae42c9332ecad93227da9da52891754653e50bec2d503ece6,0xb3a4a0bfb2dc45ee40caa0647e247644f66dd2b772fd8fca168993d82544189543f9a7c616634b3c39fbcc84924a4a699e64ba935668694de45d60913e1ecf76,0x9d3ee7f4a53229332eba49ad5fbb5e4408d609547725bd2cd3fefad51923f23b949e451e6de5ab5a4a3f05fd96fed3e22d429ee5b78c14fd0922519bbb7979ab,0x75e4d2125bf3673f69f3ce7ac9c9d72aa4bd97668c9db280ca593474a9935d4aef29fb764489d24f72cb8db929fa89ae7ae5ebe6ac1f821ec172db3217533849,0x2da4c99a364dd93e650d94e245626cf960e415a7c451b223f484f9a2a17452cd95ab35744946d642ebbd93af132dc1fa0a250a9f16beb0aee9390a9f359ae3bf,0x5cb7948890ecf72cb9bcd39a7c8c9bc6433e5d9c73ee89ca7d26f57a65d8992f1907e5b87b05fda7c35c42d1f2acd60947cfbb3e4527cbaa632167531e626bd7,0x808fb9532844174fe505b8fdb1977a65942849ca65332f99dcc4b9d9cf5e61032474951259497f268ca39650296c25d097765ef92979c96e0fc4ff9cd80967a4,0x518090b2ed1ceb28fbd50883f2dc172967cdf525b9eed33d717b3e4a27c929be643566dce99f746a541917b3a7ddef2d8cebbe32254018222932b988c737d98b,0xa57b2505ca27fd8fc28597d61444c024522dd866e73117b5642627597b32e6549b72277ca1b2904a8f22f6acb7322fcca116e23f48c4d1445d5ff28b513e4048,0x9121427e7598926f3464e29ade4f694526ca95ce45d9f96fe75c01286a274c442379a5cc1fab2a6c677f317d99fecfdcb8955f48fd5952ba48bb812f7ccbc224,0x7b5257c9976a25c89d782641f956496a49417289ff78748bd50a1f9bc2eb45c326ce910c6682a3586f1712998923313e52b991ce7664859cc1736e7ff3289dca,0xe72e6f63983f289f19b9838b3d797ed99112614e2b2acb9f63f37a9d22f932e3913af2ca1894888972a25592bded49c19ebcbf4cc8692a271290eb9ab24ff9f,0x47f499e9a041acc44398a7cd0aacdbe60835332bc9d3996e7dcc8f92a67dcc99d6ad391f95e4aaf230b2874675cb40bfb2dca27fd8fe32d307e2295ccb7282e9,0xc76]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:37=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=37) (nx:=stop_x_10) (stoph 36 317 [0x142fb0a97b17b417dfb45f6bdaf7efdfb2c27dfb2e24a65497dfb]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 1535797226422026080
def wit : Circuit := ⟨[⟨.and,[0,4]⟩,⟨.or,[5,0]⟩,⟨.not,[6]⟩,⟨.or,[0,3]⟩,⟨.and,[2,1]⟩,⟨.or,[10,6]⟩,⟨.or,[11,3]⟩,⟨.or,[5,8]⟩,⟨.and,[9,11]⟩,⟨.and,[2,7]⟩,⟨.and,[13,14]⟩,⟨.or,[12,15]⟩,⟨.not,[16]⟩,⟨.and,[17,18]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 5) (p1 := 7) (p2 := 23) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128103__k14

theorem PEqualNP.Outside.V_meta_128103__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1535797226422026080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1535797226422026080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128103__k14.upper, PEqualNP.Outside.V_meta_128103__k14.lower⟩
