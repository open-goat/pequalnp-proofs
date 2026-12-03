import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128094__k13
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
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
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
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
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
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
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
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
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
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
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
     match aa8 c.2.2.2.1 i with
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
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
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
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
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
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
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
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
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
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xaa00aa00aa00aa000f000f000f000f000000aaaaaaaaaaaa0000aaaa0000aaaaaaaa0000aaaa000000000000ffff0000ff000000ff000000ffff000000000000,0xfff0fff0fff0fff00000cccc0000ccccff00ff0000000000fffff0f0f0f0f0f00f0f00000f0f00000000ff000000ff00cc00cc00cc00cc000a0a0a0a0a0a0a0a,0x2222222222222222f0f0fff0f0f0fff04444cccc4444cccc00aaaaaa00aaaaaacccc0000cccc000000ff000000ff000022aa22aa22aa22aafffffffff0f0f0f0,0xc0c0c0c0c0c0c0c00ff0000ffff0000fffff0f0fffff0f000000000aaaaaaaa8888888888888888aa000000aa000000ccc0ccc0ccc0ccc0ff00ff000000ff00,0xa0aaaaa0a0aaaaa0000ccccccccccccffffccccffffccccffff0000f0f000000000ff00ff00ff00a0a0a0a0a0a0a0a0f0f00000f0f00000eeeecccceeeecccc,0xffffccccccccccccf0ff0000f0ff000000000000f0f0f0f0fff0f0f0fff0f0f0fff0fff0f0f0f0f00000f0f0f0f0f0f0ff005500ff005500ff00ff000f000f00,0xaaaa0a0aaaaa00ff00ff00000000ff00ff00cc00cc00fff0fff0f0f0fff0ffffffff0000aaaa00aa00aa00aa00aa33330000333300000f0000000f000000,0x3030303030303030f000f000f000f000fff00000fff0000000cc00cc00cc00ccffff55550000000000000000ff00ff00ffff00ff00000000ff000000ffff0000,0x33ff000033ff0000ffffffff0000ff00ff003300ff00330000000000aaaa0000c0c0c0c0c0c0c0c05500ff005500ff0055ff000055ff0000ff00cc00ff00cc00,0xf0f000f0f0f000f000000000fffff0f033003300330033003f003f003f003f00ffffff00ffffff00faf0faf0faf0faf0aaaa00aaaaaa00aa0000f0f00000f0f0,0xffff00000f0f00007070707070707070ff000f00ff000f0000000a0a0a0a0a0a00cccccc00cccccc0a000a000a000a00ff00f000ff00f0000a0a00000a0a0000,0xff00ff005500ff00222a222a222a222a00000000ff00000050f050f050f050f0aaaa2222aaaa2222cc00cccccc00ccccfcf0fcf0fcf0fcf0000000000f0f0000,0xffff000055550000f000ff00f000ff000f0f0f0f00000000ff00cc00cc00cc00cc000000cc000000ffffff000000ff0044cccccc44ccccccff00ff0055005500,0x5f005f005f005f00aaaaaaaa000000000000ffff00000000aaaaaaaa0000aaaa0f00ff000f00ff000000aa000000aa00ff0000000f000000ffffffffcccccccc,0xff00000000000000fffff0f0000000005050505050505050a0aaa0aaa0aaa0aaffff333300000000fafaf0f0fafaf0f0aa00aaaaaa00aaaa3300ff003300ff00,0xffffffffff00000000aa00aaaaaaaaaaffffcc00ffffcc00ffffcc00cc00cc00f0f0c0c0f0f0c0c0aaa0aaa0aaa0aaa022aaaaaa22aaaaaaffffffffffff0000,0xf0f0fafaf0f0fafaff000f000f000f0000ff000033ff0000ffccccccffcccccc2222aaaa2222aaaaffffaaaaaaaaaaaadd00dd00dd00dd00ffffffff0000f0f0,0xcccc00cccccc00cc4444444444444444ffff0000ff00000000000000ffffccccffffff00ff00ff00ff000000cc000000ff550000ff550000ff00ff00ff000000,0xffff2222ffff2222fcfcccccfcfccccceeaaeeaaeeaaeeaa880088008800880044cc44cc44cc44cc0c000c000c000c00eecccccceeccccccff00550055005500,0xffffff00000000a0a0aaaaa0a0aaaaf0000000f0000000ffff0000cccc000000aaaaaaaaaaaaaa0000ccccffffccccffffaa00ffffaa00ccccc0c0ccccc0c0,0xf000f0f0f0f0f0f0fff0f0f0fff0f0c0c0ccccc0c0ccccff00ff000000aa0000f0f0f000f0f0f0aaaaa0a0aaaaa0a0ffffa0a0ffffa0a0f0f0f0f000000000,0xfffff5f5f0f0f0f0dddd0000dddd0000ffffc0c0ffffc0c0aaaa000000000000f0f0fcfcf0f0fcfcf5ff0000f5ff000000f000f000f000f0cc00ff00cc00ff00,0xffffffff0a0a0a0a0000888888888888eeeaeeeaeeeaeeeaf5f50000f5f50000aaaaaa00aaaaaa00ff00ff00f000f00000ff0000aaff000000aa00aaaaaa00aa,0x22aa22aa22aa4c4c4c4c4c4c4c4cffff0f00ffff0f00c4c4ccccc4c4cccccccc4444cccc4444f0f0f0f0fffff0f0ff00ff00ffffff00ff000000ff00ff00,0xffffffff0000ccccaa00aa000000aa000fff00000fff0000ffffff0000000000ff000c000c000c00fffffff0f0f0fff0ffffffffff00ff000a00aaaa0a00aaaa,0xffff0000ffff0000aaaaaa22aaaaaaffff0f000f000f000c00cccc0c00ccccffffffff0a000a00f030f030f030f0300aaa0aaa0aaa0aaacccccccc00000000,0xff00ff0000000f00f0f0faf0f0f0faf00aaaaaaa0aaaaaaa000aaaaa000aaaaaffff0a000a000a00fffffffff0f00000ccff0000ccff0000fcfcf0f0fcfcf0f0,0xfff00000fff00a00aa000a00aa00a2aaa2aaa2aaa2aafff0fff0f0f0faf0cccccccceeeecccc00aa0000aaaa000000aa000000aa0000ff330000ff330000,0xf0ff0f00f0ff0f033000000330000000000aa00ff00ff00fafaf0f0f0f0f0f0faf0f0f0faf0f0f0ff00ffaa0000aaaaeeeeeeeeeeeeeeeec0ccc0ccc0ccc0cc,0xfff0f0f0f0f0f0f00000cccc0c0cccccffff0a0a0a0a0a0a333f0000333f0000f500f500f500f500dcdcdcdcdcdcdcdcffffffffaaaa00000c0c00000c0c0000,0xffaaff00ffaaff00fffff0f00000f0f0ffffffffaa00aa000f0f0f000f0f0f00000000000a0a0a0a00f000f0f0f000f0aa00aa000a000a0000aa22aa22aa22aa,0xaa22aa22aa22aa22ffccffccffccffcceecceecceecceeccaa88aa88aa88aa888c8c8c8c8c8c8c8cffffffff0f000f00cf00cf00cf00cf00ffff000000ff0000,0xf0f0f0f0fafafafaaa000000aaaa00000a0a000a0a0a000af0fcf0fcf0fcf0fc88880000888800000000ffffffff0000ffffffff0000aa00f0f050f0f0f050f0,0xffff0c0c0c0c0c0cffff0c000c000c000000aaaaffffaaaaffffaa00aa00aa0000ff0000f0ff0000ffff0000f5f50000ffffccc0ffffccc05f5f00005f5f0000,0xaa00aa00aaaaaaaaff0f0000ff0f0000aaa00000aaa00000ffff0f0f00000000aa002200aa002200f5fff5ff000000000000aa00aa00aa00ffff00000f000000,0xfff0fff00000fff0cc00eeaaeeaaeeaaeee0ccc0eee0ccc0aaaa0a0aaaaa0a0acccccc00cccccc00eeccaa00eeccaa00f0f05050f0f05050ffffaaaaffffaaaa,0xff00f0fffff0f0aa00aaaa0000aaaaff00000055000000ff00ffaaff00ffaaff00ff00ffaaff00faf0faf0f0f0faf0ffff00000a0a0000ffff0a00ffff0a00,0xaaaaaaaa0a0a0a0aaa00aa000000000000000000aa00aa0000000f000f000f00fcffccccfcffcccc0a0000000a000000f0faf0faf0faf0fafff00000f0f00000,0xff00f000f000f000ffffffffccc0ccc0ff000000ffaaaaaaffff0000aa000000a0aaaaaaa0aaaaaaffff00000a000000ffffffff0f0f0000ffffffffcc00cc00,0xccccccccccccccff00ffccff00ffcc0000aaaa00aaaaaa55ff55ff00000000ffff55ff00000000f0fff0fff0f0f0f0f500ff00f500ff00ff00ff00cc00ff00,0xcccc444444444444fff0ccc0fff0ccc055ffaa0055ffaa005070507050705070a2a2a2a2a2a2a2a233ff33ff00000000a0a00000a0a00000ff00ff00fff0fff0,0xf000f00ff00ff00ff00fff0ff00fff0ffff00ccffff00cc00000c0c0c0c0c0cff00330033003300ff00ff00f000ff000000ff00ffffff00000f00000f0f0000,0xf000f00fffffffff0f0fff000000f0000000f0000cc00cccccccccccc00cc00ffffcc00cfcf0000cfcf0000fff0f5f0fff0f5f0f0f0fafafafafafa,0xfcf00000fcf00000f3f0fff0f3f0fff0cccc8800cccc8800ee00ee00ee00ee00fcfcfcfcfcfcfcfcececececececececb0b0b0b0b0b0b0b00000aa00aaaaaaaa,0xf0005000f000500000aaaaa0a0aaaaaff00dd00dd00dd000000000022aa22aaffffaaaa0000aaaaff00aaaaff00aaaaff00fff0fff0fff00ff0fff00ff0fff0,0xff000000fff0f0f00000ffff0000f0f0aa000a00aa000a00faf00000faf0000000aaaaaa0000aaaaf0fafafaf0fafafa000a0a0a000a0a0a020a020a020a020a,0xccccccccffffccccbb003300bb003300aaaa00000a0a0000ffffffff00f000f05555ffff00000000f5f0fff0f5f0fff0aa00aa00ffffaa00ffffffff00f0f0f0,0xa000a000a000a000c4c4c4c4c4c4c4c4cccc8888cccc88881f001f001f001f00f0f0a0a0f0f0a0a00f000f0000000f00ff00ff000f00ff00ffffffff33003300,0xcccceeeeccccee44ccccee44cccc55ff0000ffff0000f0f0c0c0c0c0c0c0eeee2222eeee22227700770077007700aa00eeccaa00eeccffff3300ffff3300,0xfff05550fff05550ffffffffa0a0a0a0000000f0f0f000f033cccccc33ccccccffffffff0a0aaaaa00ffffff00cccccc3333cccc3333cccc22aa000022aa0000,0xa0a0a0a0aaaaaaaa00008888ccccccccaaaa0000aa000000ff0fff0f00000000aa0a0000aa0a00005050f0f0f0f0f0f000f0f0f0f0f0f0f0aaaa22aaaaaa22aa,0xff00f000ff00f0aaaa0a0a0a0a0a0aaaa0a0a0aaa0a0a0ff00ff000f00000000000000f0f00000fff0fcf0fff0fcf00000222222222222ff00ccccff00cccc,0x3f3f00003f3f0000333322223333222200003f0000003f00e0e0e0e0e0e0e0e0f0f0fffff0f0f0f00a0aaa0a0a0aaa0aaaaa0000aaaaaaaa0000f0f0fffff0f0,0xaa00aa00aaaaaa00ff00ff00aa000000000a000a0f0f000affffffffaa000000fff00000fcf00000fff0fcf0fcf0fcf0eeeaccc0eeeaccc0cc44cc44cc44cc44,0xff00f500f500f5000ff0f0f00ff0f0f0f0fff0f0fffff0f00000cc00ff00cc0000ffcccc00ffccccf0f0ccccf0f0cccc00ff0000aaffaaaaaa0a0a0aaa0a0a0a,0xaa000000ffff00fff0f000f0ff000000f0000000000a000a0a0a0a0a0a00ff000a00ff00ffffffff22222222080808080808080822222a2a2a2a2a2a,0xa0a0a0aaaaaaaaa0000a0a0f0f0f0f000ffaaff0000aaaa00000000ffffff0000aa00aaffff00aa00aa00aa00aaaaaaff0f0f0f00000000ffffff00ffff0000,0xf000c000f000c00cccccccc0000cccc0000c0c0f0f0f0f0ffffffff30303030f3f30000f3f30000f300f300f300f3000000ff00aaaaffaaff00ffcc0000cccc,0xaaaaa0a0a0a0a0a0ccffccccccffcccc0f000f00ffff0f000f0f0f0f0f0f0000fffffffff000f00000ff00ff00cc00ccff00ff000000cc00cc00cc00cccccccc,0x33003f0033003f003c3c3c3c3c3c3c3c30307070303070700f005f000f005f0000000a0a00000a0a000000aaaaaa00aaaaaaaaaaaaaa0000aaaaaaaaa0a0a0a0,0x88aa88aa88aa88aaccccffccccccffcc55005500550055000000ffcc0000ffccffff8800ffff88003030f0303030f0302a2a2a2a2a2a2a2a8080808080808080,0x5550fff05550fff0eeaacc00eeaacc0044eecccc44eecccc0f00af000f00af00ff00ff000a000a00ffffa0a0a0a0a0a00000fff0f0f0fff0fcccfcccfcccfccc,0xff002200ff00220077ff000077ff000000ff00000fff0000aa000a000a000a00ff0077007700770000f0fff000f0fff0000022aa000022aa00000a0a0f0f0a0a,0x5500ff00ff00ff00faf0faf0f0f0f0f00000ff0000000f00ffff0f00000000000f00afaa0f00afaaffffddddcccccccccececccccececccc000a000a000a000a,0xffffffff00aaaaaa22222222aaaaaaaafffff0f0f5f5f0f000ff00ff000000aaa0aa0000a0aa0000fa00f000fa00f000fff5f0f0fff5f0f0aa00aa00aa000000,0xaa0aaa0aaa0aaa0a0f000f000c000c00fff0fff0fcf0fcf0ffffff00ffffcc000000ffff0000cccc22aa22aa00000000ffff0000cc000000f300ff00f300ff00,0xf0f0000ffff0000cccc0000ccccccccccccc0c0c0c0c0c0aaaaaaaa0000aa000000a0a0a0a0a0a0000f0000000f0000ffffccccfcfcccccfffff0f0fff0f0f0,0x333330303333303066666666666666660f003f000f003f00d0d0d0d0d0d0d0d0eaeaeaeaeaeaeaeaffffffff33330000ffcc0000ffcc00005050f0f05050f0f0,0xa000a00ffff0a000a0a2a2a2a2a2a2affff0000ccc00000fffffcf0fcf0fcf00000a2aaa2aaa2aa55ff50f055ff50f00000888800008888ff88ff88ff88ff88,0x8888cccc8888ff55000055550000ffff00f000f000f0eeeccccceeeccccc44ffcccc44ffccccff00ff004400cc00ee00ccccee00ccccfdf50000fdf50000,0x444ccccc444ccccc00f00000f0f00000ffc0ccc0ffc0ccc0cccc0000eeee0000000c000c0f0f000c00ffcccc00cccccc00ff00ccffffcccc33ff00cc33ff00cc,0xcc00cccc4400cccc0a00aaaa0a0aaaaaff000000ff000f00fff000f0f0f000f000aaaaaa0aaaaaaaf5ff55ff00000000ff00f0f0fff0f0f0f0ff0000ffff0000,0xf0ff0000f0f0000000ff0000f0fff0f00000ff000f00ff000000aaaaa0a0aaaafff50000fff5000000000a000a000a003f0033003f003300ffa0a0a0ffa0a0a0,0xaa000000ff00ff00aa222222aa2222220f0500000f050000ff00ffffff000000ff000000ff00f000aaaaaaaa00aaaaaa5f00ff005f00ff0000000000ffffaa00,0xaaaaaaaa000000aaaaaaaaff00ff00ffaaffaaffff5555ff0055000aaa00000aaa0000ffffffff4444ccccff44ffccff44ffccaaaa0000a0a00000,0xff00ffffcc00ccccfffff3f3f0f0f0f000cc00ccffff00ccc0c0c0c0f0f0c0c02200aa002200aa00ff303030ff303030f3ff0000f3ff000000000000aaaa00aa,0xf0f000000000000fff0f0f0fffff0f0fcf0f0f0fcf0f0f00f000f0000000000ffffffff00000f00aaaa0a00aaaa0a000000ff000000cc00cccceeeeeeeeeeee,0xffffffff000000f0f00000ffff000000aa00aaa0aaa0aa00ffffff00f0f0f000ff00cc00cc00ccfff0fff0fff0f0f00aaa00aa0aaa00aa0f0000000f0f0000,0xfafafafaf0f0f0f0ffff0000ffffaaaaf4f4fcfcf4f4fcfcffff0000fffff0f00000cc000000cc00aaaaaa000000aa000f000f00ff000f00cc00cc00ff00cc00,0x3333202033332020cccc8080cccc8080f0f0fcfcfcfcfcfcaaaa222222222222f0f0f0f00000f0f0000000003333000000ff00cc00ff00cc00000c0c00000c0c,0x7030703070307030bb00bb00bb00bb0070f070f070f070f00000ff880000ff88f0f03030f0f0303040404040404040407f007f007f007f003000300030003000,0xffff880088008800fff0fff000f0fff0ff0000000f0f000000aaa2aaa2aaa2aa0000eeea0e0aeeea88cc88cc88cc88ccee22ee22ee22ee220088008800880088,0xff0055000f000500bbb03330bbb0333000ff00ff004400ccff000a000a000a00ffffffff0a000000aa00aaaa0a00aaaa00aaaaaaa0aaaaaa0f00aaaa0f00aaaa,0xff00fff0f0f0f0008888880088888800000c0c0f0f0c0c33ffcccc33ffccccffffeeaaeeaaeeaa0000eeaaeeaaeeaafaf0fff0f0f0fff0ff00aa000000aa00,0xffff00f0f0f000f0ff005500f50055000000aa000a00aa00a0a0aaaaaaaaaaaaff000f0000000f000000ccccfcfcccccffffaaaa0a0aaaaaa0aaa2aaa2aaa2aa,0x5f0000005f000000ffff222222222222cc444444cc444444dd000000dd000000ff222222ff2222220000080808080808ffff0000aaaa0000cccccccc4444cccc,0xff0a0a0aff0a0a0afffff000f000f0000a0a02020a0a02020a020a020a020a02ffff5555f0f05050ff00ff00f500f500ccc4ccc4ccc4ccc43b003b003b003b00,0xa0aff0a0a0aff0a0a0a0a000a0a0a00f0505050f05050500000ff00f0f0fff00000ff00f000ff00ff0fff000f0f00000a000a0a0a000a0a0f00ffff0f000f00,0xaa00a000aa00a000f5fff0f0f5fff0f055ffffff00000000aa00000000000000ffffaa00ffff000050f050f0f0f0f0f0ffffaa00000000000f0f0f000f000f00,0x4444ccccccccccccaf000f00af000f00ffaaff00000000000f0a0f000f0a0f00e4e4cccce4e4ccccff55f050ff55f05000aaccee00aaccee00fff0f000fff0f0,0xcc00eeaacc00eeaa00f0a0f000f0a0f0f0005000f0005000ffffff55ff00ff00cc00cc88cc00cc8844cccccc4444cccccc44cccc4444ccccff0f000000000000,0x8800aaaa8800aaaa0000ff00aa00ff000000cccc8888ccccffffff00ffff5500fff0fff0f5f0f5f0aa00ff000000ff0055ff00005555000000aa00aa0aaa0aaa,0xcccccc0000ccccffccccccffffcccccc00cccc0000ccccccffccccffffccccf0f0fcf0f0f0fcf0ffffcc0000000000cf000000cf000000ff55555500000000,0xfff0f3f0fff0f3f000aa88aa00aa88aa5500dd005500dd00aa00aa88aa00aa88ffffcc00ff00cc00ffff330033003300fcf0fcf0f0f0fcf022aa22aaaaaa22aa,0xf0f0f0f0f000000ffffffff0f000000f0fcfcfcf0fcfcfcaaaa000aaaaa000a000000000f00000000000aaa0aaa0aaaff000000ff003300fff03330fff03330,0xf000f000f00000000000000ffff0f003f3300003f33000000aaa0aa00aaa0aa3330000033300000000ccccc000cccccfffcccccfffcccccccc00000ccc00000,0xf000f0f00000f0f00f0f00000f000000ff00f0f0ff00f0f0ff00fff00000f0f000000a0aaaaa0a0a00aa0aaa00aa0aaaffffaaaafafaaaaa0f000c000c000c00,0xfffff0fff0f0f0f0ccccccccfcfcccccaaaaaaaa0a0aaaaaffffff0000ffff000f0f000f00000000fcccccccfcccccccaaaaaaaaaa0000000f00ff000000ff00,0x8800000088000000fff0f5f0f5f0f5f00f0f0000afaf0000ccccc4c4c4c4c4c4ff005f005f005f000000fff00000f0f022aa222222aa22220f0f0f0f00000f00,0xf0fff0ff00000000fffff000fffff000fcfcfcfcf0f0f0f0cc00cc000000cc00ffff3030ffff303055550000ffff0000ffff00f0ffff00f0ffff00ffffff0000,0xa0a0ececa0a0ececffff4040ffff4040ffff8080ffff808033007f0033007f005f5f4c4c5f5f4c4c1f1f00001f1f00005f5f40405f5f404000cc00cccccc00cc,0x7777770077777700103010301030103040c040c040c040c08a8a8a8a8a8a8a8acececececececece0000c0c00000c0c03f0000003f000000cccceeeecccceeee,0x33cc33cc33cc33ccdddddd00dddddd008888880088888800aaaaeeeeaaaaeeeeffff8888ffff88882020202020202020707070f0707070f0aa00ee00aa00ee00,0xfdccfdccfdccfdccaaaa8888aaaa888822002200220022002222aa222222aa22222222aa222222aa444444cc444444cc55dd000055dd00003300ffcc3300ffcc,0xff00c0ffffccc0000022aa020a22aa0e000c000e000c00000a222a000a222acfcfcccccfcfccccffff0a0affff0a0a0ccc0ccc0ccc0cccc0c0f0f0c0c0f0f0,0xf0fff0f0f0fff0ffffaa000a00aa00fefcccccfefcccccffff5f5f0a0a0a0aff00ff000a0a0a0aff00ff000a00aa00f0f0faf0faf0faf00000aaaa222aaaaa,0xf0c0c0c0f0f0c0c0c0f0c0c0f0f0c0c0ffffcc00fcf0cc0000aa22aa00aa22aa33cc00cc33cc00cc0000888808088888ff00aaaa0000aaaaff00ff00f500ff00,0xf0f0ccccc0c0cccc0a000000ffff0000fffff0f000f0f0f0222aaaaa222aaaaa00ffff0033ffcc0033338888bbbb8888f0ffccccf0ffcccccccc2222eeee2222,0x22ff000022ff00007700ff007700ff00ff00ff000f0fff000000aaaa22aaaaaafafafaf0f0f0faf000aaaaaaffffaaaa00ff00fff0f000f0ff00ffaa0a0aaaaa,0xffff000affff000af5ff0000000000003b3b00003b3b0000afa0afa0afa0afa0a0ff0000a0ff00002f2f22222f2f2222ffff000022220000ffffdd00dd00dd00,0xffffff00ffff0f000f0fff000f0fff00f0fc0000f0fc00000a000a000a0a0a0a0f000f0a0f000f0afffff0f0fafaf0f00a0aff000a0aff000aff00000aff0000,0xaa0000000a00000050f0f0f050f0f0f0a0000000a0000000040ccccc040cccccfff50000f5f50000f5000000f5000000c4ccccccc4ccccccffffff000f0f0f00,0xaa00aa00faf0faf0ff00f000ff0000000a000a00aa00aa00faf0faf0aa00aa00aa00faf0aa00faf0faf0aa00faf0aa00aa000000ffff000000ffaa0000ffaa00,0xaaf0fa00aaf0faf0fa00aaf0fa00aa00a0f0f000a0f0f0f0500000f0500000f0fa0000f0fa0000aa000000aa00aa00aa00ffffaa00aa0055ff0000f5ff0000,0xf4f4ccccf4f4cccc00000000ffaaff004040c0c0f0f0f0f0fbfbf3f3f0f0f0f04444cccceeeeccccf0faf0f0f0faf0f00f0a000a0f0a000a00aa00aaf0faf0fa,0xaaee00ccaaee00ccffffff005555ff00ffffff005500ff00ffffffff5500ff0055aaff0055aaff005a5af0f05a5af0f0ff44ffcc4444ccccaaaa000000aa0000,0xff00550000000000000000000a0a0000eecccccceeeecccc0000aaaaaa00aaaa4444cccc44cccccccceecccceeeeccccffaaff00aaaa0000ffff000000f00000,0xaaaaf0f0fafa0000aaaaff00ffaacc00cc00eeaaeeaaff000000ffaa00000f0f00000505000000ffaaff0000000000000000ff005500ffffffffff005500,0x88aaaa0088aaaaff000000ff00aa00fafa0000f0f00000bbbb000033330000faf0faf0fafafafaf0faf0fafafafafacc008888cc0088885f5f000055550000,0xffffcc0000008a8a8a8a8a8afc30fc30fc30fc3030ff000030ff0000f3000000f30000000c0000000c0000000cff00000cff0000ffffff0055555500,0x20aaaaa020aaaaa22aa22aa000022aaffff22aa22aa22aa020a22aa020a22aaff00ff00220022002200ff002200ff00ffff22aaffff22aa20a020a020a020a0,0xf0ffc0ccf0ffc0ccccccf0f0ccccf0f0000088aa88aa88aaffff000033000000aaaa22aa22aa22aaaaaa8800880088000000880088008800aaaa8800aaaa8800,0xff00ff0033000000ff0033000f000300ff003300cc000000ff00ffcccc00cccc0f0003000f00030000008888aaaa8888fff0fcf0f0f0f0f000aa22aaaaaaaaaa,0xff00f033ff30f0ff00f000cc00c000f0fff0ffc0ccc0ccfff0fff0ccc0ccc00000aaaa8888aaaaffffff00cc00ff0000ffccff0000ccccffff3333ff003300,0xf3fff3ff00000000ffff0c00ffff0c005f5500005f55000000f000f0ffff00f0fffffffff00000000f0f0c000f0f0c0000ff000000cc0000f0f0fff0f0f0fcf0,0xa0aaa000a0aaa00aaaa0a000a000a00f0f0f0f0fff0f0f000ffffff00000f00ffff0f00ffff0000ffffffff0a00aaaafffff0ff00000000f0ff0f00f0ff0f00,0xf0f0ccccfcfcccccf0f0aaaafafaaaaa0f00f0f00f00f0f0f0ff00fff0f00000fff0ff00f0f000000a0aa0a00a0aa0a0a0aa00aaa0aa00aa000a00aa000a00aa,0xfffffffffff0f0f00f0f0c0c0c0c0c0c5f0055005f00550022aaa2aa22aaa2aaff00f000fffff0f0fffff0f0ff00f000ff00ff00fffffff0fffff0f00f0f0000,0xf0fff0f0000ff003f3f00003333000000ff0000000f000022aa22aaa2aaa2aaff5500005f550000ff00fffff000f0f0ffffff00f0f0f000aaaa0000aaaa0a0a,0xf0f00000f0f0000000000fff0f0f0c0ccccccc0ccccccccc0c0c0ccc0c0c0eeaaaaaaeeaaaaaa00aaaaaa0000000000a0a0a000a0a0a000aaaa0000aaaa00,0xfff0fff0f0f000f00f0f0f0000000f000f000f000f0f0f00aaaaaa00aa00aa00ffff000033330000aaaaaa00aaaa0000f0fffff0f0fffff0aa0000aaaa0000aa,0x3300000033330000cc000000cccc0000ff00ff00ffff0000003300003333000000cc0000cccc0000fffffff0fffff0f0222a222a2a2a2a2affffffffcc00cccc,0xc0c0c8c8c8c8c8c8ffff00005f5f0000fcfcf4f4f4f4f4f4ffff0000dddd0000c0c0e0e0e0e0e0e0f0f0f8f8f8f8f8f800f0f0f00000f0f0f0000000f0f00000,0x333300003f3f000000aa0aaa0aaa0aaa00aa88aa88aa88aa0f0f00003f3f0000ff0000000000ff000000ff00ff00000000cc88cc88cc88ccfcfcdcdcdcdcdcdc,0xffff00aaffff00aa0f0f000a0f0f000afffff0f0ffff00008800cccc8800cccc0000faf00000faf0bb330000bb3300000a0a00000a0a0a0aff000a00ff000a00,0xf2faf2faf2faf2faffff303030303030ff000c00ff000c0044444444cccccccc0000ffff0000ff000a0a0000aaaa0000bbbb333300000000b0b03030b0b03030,0x33330000ffff0000ff00ff000000330000ff33ff00000000ff00cc00000000000f0f000c0f0f000c0000cc00cc00cc0030f030f030f030f0dd550000dd550000,0xf0f0ffff00000000ff0fff00ff0fff002a2a22222a2a2222ff00ff000000f000cc000c00cc000c002a222a222a222a22cfcccfcccfcccfcc00000000ff0f0000,0xfcf0fcfcfcf0fcfcfffffffff0f000f0a0a0aaa0a0a0aaa0c0c0c0c0cccccccccc00cc000c000c00fff0f0f0ff0000000f000000ff000000f0f0f0f0fff0fff0,0x909090909090909060606060606060603333303030303030f0f0303030303030f0f05050505050500f0f0f0f0f000f00aaaaaaaaaa00aa00aaa0aaa0a0a0a0a0,0xb0a0b0a0b0a0b0a08c888c888c888c886a6a6a6a6a6a6a6a3f001f003f001f003f007f003f007f002300ff002300ff003f3f20203f3f20201f0000001f000000,0xe2e2e2e2e2e2e2e22e2e2e2e2e2e2e2eb8b8b8b8b8b8b8b8747474747474747400003c3c00003c3cccccc0ccccccc0ccffff80aaffff80aa0000bfaa0000bfaa,0x3030b0b03030b0b0c0c0e0e0c0c0e0e00c0c4c4c0c0c4c4cc0c0d0d0c0c0d0d0cfcf8a8acfcf8a8a3f3f2a2a3f3f2a2ac0c08080c0c08080dcdc0000dcdc0000,0xff003f00ff003f00ffff3f00ffff3f0080aa80aa80aa80aa1500150015001500bfaabfaabfaabfaa2a002a002a002a00bf00bf00bf00bf000c0c8c8c0c0c8c8c,0x5555505055555050babababababababaaeaeaeaeaeaeaeae0000fcfc0000fcfc5454545454545454a8a8a8a8a8a8a8a83232323232323232c8c8c8c8c8c8c8c8,0x5030503050305030dddd8800dddd88007788778877887788ffff8f00ffff8f00ffff0070ffff0070aa8aaa8aaa8aaa8affff2020ffff2020fafafafafafafafa,0xff70ff70ff70ff7070007000700070007070507070705070eeeeaa22eeeeaa22103050f0103050f03300770033007700303070f0303070f088a888a888a888a8,0xbb88bb88bb88bb88dd88dd88dd88dd88f0f07070f0f07070f070f070f070f0700000707000007070ffff7070ffff70708f008f008f008f000070007000700070,0x2222220022222200eeeeeecceeeeeeccaaccaaccaaccaacc8c0c8c0c8c0c8c0cdcfcdcfcdcfcdcfc000044cc000044cc44cc000044cc0000d0f0d0f0d0f0d0f0,0xffaa0000ffaa3322332233223322cc88cc88cc88cc88ff22ff22ff22ff220000eeee0000eeee00ee00ee00ee00ee8888aa888888aa88888888aa888888aa,0xf5f5c4c4f5f5c4c408cc08cc08cc08ccffaaffaaffaaffaa333333003333330055555500555555005544554455445544ddccddccddccddcccceecceecceeccee,0xccccc4cccccc0000aaaaa0aaaaaaffff00ff0a000000ff00aeaaaeaaaeaa0022002200220022fc00fc00fc00fc00ff0aff0aff0aff0af333f000f333f000,0x5af0f0f05af0f0f0ffff55ff0a000000f00a0a0af00a0a0a00ff0000f5f50000ff0000000a0a0000ffffff000a00ff00f5f5ccccc4c4ccccfffff0f0faf0f0f0,0xff00cc004400cc00f4ffccccf4ffcccce4eecccce4eecccc000a000a0f0a000a0fa5f0f00fa5f0f055ff0000aa00000055ffcccc44cccccc55ffffffaa000000,0xff0022aaff0022aaf3ccccccf3ccccccff00000000aaaaaafff0faf0f0f0faf000ffaaffff0055000ff0aff00ff0aff00ff0a5f00ff0a5f000ff00cc004400cc,0xff00dd005500dd00f3f0ccc0f3f0ccc0aaaaa2aaa2aaa2aaffff0000fcf00000a0a0a2aaa2aaa2aacc00eeaace0aeeaa00ff000022ff22aaff000000ffaa22aa,0xcc0ccc00cc0ccc000f0fff00ff0fff0eec0ccc0eec0ccc000ffffff00c0ccc00e0aeeea0e0aeeeaffff0f000c000c00000aaaaa020aaaaa000aaaaa222aaaaa,0xff005f0055005f000f00f0f00f0ff0f0000ff0f00f0ff0f0000f00f00f0ff0f0f0ff00000f000000ffff00000c000000333ccccc333ccccc0330333003303330,0xffff00f0ff0f0ff000000ff000a00f0fffff0f0f0fff0ff55555500aaaaaaf05a5a5af05a5a5affffaa000a000a00aa00aaaa0a0aaaaa00fffffffff0f0f0,0xff005500ff000c0ccccc0404cccc0000dd00dd00dd00fff0f0f0f0f0fff00ff0f0f00f0ff0f033cccccc3333ccccf00ff0f00f0ff0f0cc33cccc3333cccc,0x3b0000003b00000000ff00a0ffffa0a02f0022002f00220000ff0000ddff0000ff002200ffff222200ff0022ffff2222fff02220fff02220ff00ff8800008888,0xff00ff0a00000a0aff0aff000a0a0000fffff500f500f5000a00ffff0a000a0000000000f5ff0000ffff0a0000000000ffffc4c4c4c4c4c4ffc4c4c4ffc4c4c4,0xff00ffff0a000a0affff00ff0a0a000affffff000a0a0a0000ffffff000a0a0aff0000000a000000ffff55550a0a0000f5ff00ff00000000faf0fff0faf0fff0,0xf5fd0000f5fd00000000ff000a0aff0aff000000ff0a0a0a0000ff000a00ff00ff000000f50000000000ff00f500ff000000ccccc4c4cccc00ff0000f5ff0000,0x55ffffff0000aa00faf000f0faf000f00a00faf00a00faf0faf050f0faf050f05af05af05af05af00a0a0a000a000a00f5ff0000f5f5000000000000ff0a0a0a,0xaa00ffffaa000000aa000000faf0f0f055fff0f055fff0f050f0f0f0f0f0f0f0faf0f0f0f0f0f0f044ccccccccccccccf5ffffff00000000ffff55ffaa000000,0xfaf00000aa0000002a0022002a0022000000cccc44ccccccffff00ffaa00000000ffffff0000aa0055ff55ffaa00aa0055ff0000f5fff0f0ffffaa000000aa00,0xffffffff00a0f0f000faf0fa00faf0fa0f0f0a000a000a00aa000000aa00a000aa000000faf00000aa000000aa000a00aa000000af0f0000aa00a000aa000000,0xffffcccc4444ccccff44ccccff44cccc00aa00aaffaa00aa0faa00aa0faa00aaf0aa00aaf0aa00aaff550000ff55f050ff5500000f050000ff550000fff5f0f0,0xaaaaff000000ff005555ffffaaaa000055ffffff5500ff005500ff00f5f0fff000aaff0000aaff00ffaaff005500ff00ff55ffffaa00000000fa00f0fafaf0f0,0x5500ff0005000f005500ff00f500ff004444ccccc4c4ccccaa000000fa00f000f500ff005500ff00fa00f000aa00000044c4cccc44c4ccccff00ffffaa000000,0xffff5500ff00550000f0a0f0f0f0f0f0fff0f5f0f0f0f0f000cc88ccccccccccff005500fff0f5f0ff0f5f0f00000000ffffffff00f0a0f0aaaaf0f0fafaf0f0,0xaa00ff00aa00fffffafaf0f0fafacc00aaaacc00aaaafffffffff0f0fafaff00ffff0000aaaa00ffffff0000aaaaff00550000005500ff005500ffff5500,0xff00ff00aaaaffaa00ff000055550000ffffcc00dd55cc00ccffcccceeffcccc00ff00f0aaffa0f0fff00000f5f00000ff00ffcc5500ddccf0ff0000faff0000,0x2f002f002f002f000000aaaa8a8aaaaa00ff0030ffff3030a2aaaaaaa2aaaaaaff00ff0c00000c0cff0cff000c0c0000f3f3ccccf3f3cccc0c000c00ffff0c00,0xffff0000dd550000dd550000ffff0000ffffdd5500000000ffffffff000022aa00000000ffff22aaffff22aa000000000f0f020a0f0f020af0f020a0f0f020a0,0x8800aaaaaaaaaaaaaaaa22aa0000000022aaaaaa0000000022aa22aa020a020a22aa22aa20a020a0f2fa22aaf2fa22aa20a020a0f0f0f0f0fdf5fdf5f0f0f0f0,0xfcc00cc0fcc00cc0f0c000c0f0c000c0a02aaaa0a02aaaa00000c000c000c000f0f0c000c000c0033ff22aa22aa22aa00ffffff0000cc00f3fff0f0f0f0f0f0,0xffffc0c0f0f0c0c0fff0ffc0f0f0c0c00f0033000f0033000000cccc3333cccc3300cccc3300cccc3300ff0003000f0000ff0000ffff330000cc00ccffcc00cc,0xf0c0f0f0f0f0f0aa002200aaaa222200aa0022aaaa2222aaa02220aaa02220fafaf2f2f0f0f0f0fff0fff0f0f0f3f00000c0c0f0f0c0c0fff0ccc0f0f0c0c0,0xfcf0fff0f0f0fff00202aaaa0a0aaaaafffffcfcf0f0fcfc00002222aaaa2222aa00aa8800008888ff00330000003300ff003300ffff3300ffff3300ff003300,0xff0000fffff000f0ff0000f3ff0000f000ff00c000cc00ff0fff00cf0fcc000f00ffff0c00ccccfff00000fff03330000fffff000cccccfff00000ccc00000,0xf5ff555500000000ffff0f0000000f000f00ffff0f000000aa0a000aaa0a000a33f0fff033f0fff055f0fff055f0fff000000000ffffccc00000aaaa0aaaaaaa,0xfc00ccccfc00cccc0a0a00aa0a0a00aa0a00aaaa0a000a00ffff00ff0f000000f0fff0ff0f000f00ffffffff0c00ccccfc00cc00fc00cc000c0f0c0c0c0f0c0c,0xaa000a0aaa000a0a00aa00a0aaaaa0a00f0faaaa0a0aaaaafcf0ccccfcf0cccc0f0ff0f000000000000f00f0000f00f00f00f0000f00f000a2aa22aaa2aa22aa,0xfffff0f00f0ff0f00000a0a0aaaaa0a0aa00aa0a00000a0aff00f0000000f000ff00f000fffff000fffff000ff00f00000ff0000fffff0f0ff000000fffff0f0,0xff00ffff0f000000f0f0ffff0f0f0000ffffff00f000ff00f00fff00f00fff00ffc0ffccc0c0cccc0f0ff0f00000f0f0000ff0f0000ff0f00a0af0f00a0af0f0,0xcccc4444c4c44444ff550000f555000000ff0000f0f000000000aa000a0aaa0aaa000000aa0a0a0a0aaa00aaaaaa00aa00aa0aaa00aaaaaaaa0aaa000a0a0000,0xaaaaaa00aa0aaacc00cccc0c00ccccaaaa00aaaaaaa0aaaaaaaa00aaaa0a00aa00aaaa0a000a0aaaaa00aa0a0a000aaaaaaa000a0a0a0000aaaaaa000a0a0a,0xffffffff00a0a0a0ff005f00ff005f0055ffff0055ffff00a0ff0000aaff000000aaaaaaf0fafafaaa000000aaa0a0a0aaaa00aa0aaa00aaff0055005f005500,0xf0ffff00f0ffff0000f0f0f0fffff0f0222a2a2a222a2a2a00aa000000aaaaaa00a0a0a0f0f0f0f0fff5f5f5f0f0f0f000888888ccccccccff5f5f5f00000000,0x2a2a222a2a2a222ac4c4ccc4c4c4ccc4ffffff00f0f0ff00aa00aaaaaa0000000000ff0000ffff0000ffff000000ff000000000000ffff00ffffffff00ffff00,0xffff000affff0a0af0fa0000fafa0000aaaaaaaa88008888aa00aaaaffffaaaa0000ff000f0fff000000ff00aaaaff000000aa00aaaaaa00c0c0ccc0cccccccc,0x2222aaaa22aaaaaaccfcccccfcfcccccaa0aaaaa0a0aaaaaaaaa000aaaaa0a0a000ccccc0c0cccccfffcccccfcfccccc333f00003f3f0000ffffccc0ffffc0c0,0x33330000bbbb000000000f0f0f0f0000f0f0fffffffff0f0aaaa00000000aaaa0000aaaaaaaa0000fcccccccfcfccccc0aaaaaaa0a0aaaaafaf00000fafa0000,0xaaaaaaaaa0a0aaaacccc0000cfcf0000555500005f5f000000ff0000ccff00000a0a8a8a8a8a8a8af0f00000fcfc0000f0f0f0f0fafaf0f0f0f00000fafa0000,0xff007700ff007700f0f0f8f8f0f0f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0ff00ff00aaaaff0022aa22aa22aaaaaa222222aa22aa22aacccc0000fcfc0000,0x22ff222222ff22222222ff222222ff22ddddd0d0ddddd0d02f222f222f222f22ddd0ddd0ddd0ddd000000000ffff222222ff22ff00000000fdf0fdf0fdf0fdf0,0xffff0000a0a00000ff00ff00a000a000a000ff00a000ff0000000000ffffa0a0ff00a000ff00a0002222ffff2222222222ff22ff22222222ff22ff2222222222,0xffa0ffa0a0a0a0a0a0ffa0a0a0ffa0a0a0a0ffa0a0a0ffa05f5f5f005f5f5f00afafa0a0afafa0a0ececa0a0ececa0a0a0eca0eca0eca0ececa0eca0eca0eca0,0x88000000880002020a0a02020a0affffffff00000a0aff00f500ff00f500fffff5f50000000000000000ffff0a0aa0a0ffffa0a0a0a0a0ffa0ffa0a0a0a0,0xf0f0a000f0f0a00af0f0000af0f0000ffff50f0ffff50f0c4ccc4ccc4ccc4cc050f0000050f0000c8c0c8c0c8c0c8c0f4fcf4fcf4fcf4fcffff44ccffff44cc,0xa000aa00a000aa00af0faa00af0faa00ffff55ffffff000088008800ccccccccffff000055ff00000000ffff0000aa0044cc44cccccccccccccc44cccccc44cc,0x88cccc0088cccccc440000cc44000000000000ffff00aa33bb000033bb0000fcf4fcf4fcf4fcf455ff55ff55ff000055ff55ff50f050f0aa00aa00a000a000,0x5000f0005000f00ff55ff55ff550000ffaa00aaffaa00aaff55ff55f050f0500faf00aa0faf00aaccee00aaccee00aa00000000ff550000ffffffffff550000,0xafaa0f00afaa0f00aafa00f0aafa00f0faaaf000faaaf000aa220000aa220000f5f5fffff0f0f0f0aaff00ff00000000a0f000f0a0f000f0cc44cccccc44cccc,0x3300bb003300bb00fcfcf4f4fcfcf4f4aaff00ffaaaa00005555ffff5500ff00aaaaff00aaaaff00aaaa0000fafaf0f05555ffff5050f0f0fafaf0f0aaaa0000,0xf0f0fafa0000aaaa00f0aafa00f0aafaf000faaaf000faaa00ccaaee00ccaaeeff00ff00ff00550000cc88cc00cc88cccc004400cc004400f000fa00f000fa00,0xff000000ffaa0f000f0005000500aaaaffaa0000ff0055000000ff000000ffaaaaaaff000000ff00aa00ff000000fa00fa00f000f000bb00bb0033003300,0xfffff0f0555550500f000f00afaaafaafff0fff0555055500000ccccaaaaeeeecccc0000eeeeaaaa00cc00ccaaeeaaee0f0f00000f0f0a0a00cc00cc88cc88cc,0xff0c0c0cff0c0c0c0c00ff000c00ff00ff00f300ff00f300aaaaa2a2aaaaa2a2a2a2aaaaa2a2aaaa5d5d00005d5d00005d005d005d005d000f0f0000afafaaaa,0x3030ff303030ff30cfcfcf00cfcfcf00ffff000030300000ff00ff00300030003000ff003000ff0000000000ffff3030ff003000ff003000000c0c0c000c0c0c,0xa8a0a8a0a8a0a8a0dd55dd5500000000ffffffff22aa22aad050d050d050d0503030ffff3030303030ff30ff30303030ff30ff303030303030ff303030ff3030,0xcf0fcc00cf0fcc00cc00fcf0cc00fcf033ff30f033ff30f0fcf0cc00fcf0cc000000000033ff000033ff000000000000f3fff0f0f3fff0f0030f0000030f0000,0xf0c0ffccf0c0ffccffccf0c0ffccf0c0cc00ffffcc00cc0033ff33ff33ff0000ccffcc00ccffcc00cc00cc00fcf0fcf033ff33ff30f030f0fcf0fcf0cc00cc00,0xff330000fff3f0f0fff3f0f0aaaa0088aaaa00880f0300000f030000a0a8a0a8a0a8a0a8faf2faf2faf2faf2ffffffff0000ffcc0f0c00000f0c0000,0xff33ff33ff330000ffcc00ccffcc00cc00cc00ccf0fcf0fcff33ff33f030f0300fcf00cc0fcf00cc00ccf0fc00ccf0fcff33f030ff33f030f0fc00ccf0fc00cc,0xfc00f000fc00f000a8a8a0a0a8a8a0a0dd005500dd005500f2f2fafaf2f2fafa3300ffff330033003f0f33003f0f3300ccffc0f0ccffc0f000000000ffff3300,0xfcfcf0f0cccc0000cfcc0f00cfcc0f00ccfc00f0ccfc00f03330fff03330fff0fcccf000fcccf000ff00ff00cc00000088aa00aa88aa00aa03000f0003000f00,0x3333ffff33330000ccff00ffcccc00003333ffff3300ff00ffccff00cccc0000ccccff00ccccff003333ff003333ff00cccc0000fcfcf0f03333ffff3030f0f0,0xff00330000000000f000fc00f000fc00a0a0a8a8a0a0a8a8aaaa22220000000000aa002200aa0022fafaf2f2fafaf2f2ff00ff00ffffffccff00cc00ffffcccc,0xccccf0f0fcfcffff3333f0f03030f0f0fcfc0000cccc0f00cfcc0f00cfcc00f0ccfc00f0ccfcf000fcccf000fcccffff3333cccc000000000000ff003300,0xfc00fc00f000f000dddd000055550000dd00dd005500550033ff00ff33330000ff33ff00333300003f330f003f330f00ccc0fff0ccc0fff033ff00ff00000000,0xffffff00cccccc00f0f0ffffc0c0ccccfffff0f0ccccc0c033000000ff000000ffccccccff000000cc00ff000000ff00ff00cc00ff000000fcfc0000f0f00000,0xf000fffff000f000ffff0000f0000000a000aaaaa000aaaa00000000fffff000aaaaa000aaaaa0000000ff003300ff000f0f00000c0c0000ffff00ffcccc00cc,0xaaaa00a0aaaa00a0fff0fff0fff00000ffffffff0000fff000000000fff00000fffffffffff00000555f0000555f00000000aaa00000aaa08880888088808880,0xffff0000f0ff00000000ffff00000f00aaaaa0aaaaaaa0aaffffc0ccffffc0cc0fff00f00fff00f000f00000ffff000000a0aaaa00a0aaaa00000000ffff00f0,0x55005f0055005f00f0f0fffff0f00000f0f0ff00f0f0ff00ff00ff00f00000000c00cc000c00cc000f0000000f000f00f0fff0fff0ff00000fff0f000fff0f00,0xff00ff000000f000fff0ff00000000ff000f000000000000ccc0cc00ccc0ccff00ff00ff00f00000000000ff00f000ff00f0000000000022222a2a22222a2a,0xaaaaa0a0aaaa00000fff00ff0f0f0000f0f0fffff000ff00c0c0ccccccccccccccc0ccccccc0cccc00000000ff0fff00ff0fff000000000000fff0ff0000f0f0,0xaaaa0000aaaaa0a000cc00ccc0ccc0cc0000fffff0f0f0f0ff000000ff0f0000ffff00ffffff00f0f0f0fff00000ff00f000ff000000ff00a0a0aaaa0000aaaa,0xcc000000ccccccccffffffff3300000000000000ffccccccf0000000ff000000ff0f0f0fff000000ff000f00ff0000003f003f00330033005f005f0055005500,0xfcfcf0fcfcfcf0fcaaaa00aa00000000fafaf0fafafaf0faa0a000a0a0a000a0a0a0a0aaa0a0a0aafcfcfcf0fcfcfcf0fafafaf0fafafaf0f0fffffff0f0f0f0,0x8800888888008888f0f0f0f0f0f0fff00f0fff0f0000000000000000f0f0fff0f0f0fff00000000030303330303033300c0c000c0c0c000cc0c0ccc0c0c0ccc0,0xff33000033330000f0fcf0fcfcfcfcfcaa22aa2222222222000000aa0000aaaa0088008888888888a0aaa0a0a0aaa0a030f0303030f03030faf0fafafaf0fafa,0xf0f0fffff0f0fff0aaaa0000aaaa00aa0000cccc00cccccccccc0000cc0000000f0f0f000f0f00003330333030303030000c000c0c0c0c0cccc0ccc0c0c0c0c0,0x33ff000033330000fcf0fcf0fcfcfcfc22aa22aa222222220000aa000000aaaa8800880088888888fffff0f0f0fff0f00f0f00000f0f0f00aaaa0000aaaaaa00,0xcc00cc00cc000000cccccc00cc00cc00cccc0c0c0c0c0c0cccccfcfcfcfcfcfc00ff00ffffff00000f0f000f0f0f0000aaaa00aaaaaa0000a0aaa0aaa0a0a0a0,0x2222aaaa222222225500ff0055005500fafaf0f0fafafafaccccccccccffcccccc00cc00cccccc00ff00ff00fff0ff00ff00ff00ff33ff0000cc00cc00cccccc,0xffffaaaaffff000055005500ff00ff00000000000000aaaaffffffff00aa00aaf000ff00f000f000a0a0aaaaa0a0a0a03300ff0033003300fcfcf0f0fcfcfcfc,0xffffccccffff000033003300ff00ff003333ffff00000000ffffffffcccc0000ffccff00ffccff003030f0f03030f0f000000000ffccffccffff0c0cffff0c0c,0xaaaaaaaa00aa00aaffffffff00ff0000000000000000ff00ffff0f0fffff0000f000f000ff00ff0000ff00ff00f000f0fffffffffffff0f000000000fff0fff0,0xff000000ff00ff00ff0000ffff0000ffffff00]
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
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 5 15 s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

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
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 7 8 0x1249 0x7fff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0x6e6e6e6e6e6e6e6e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,5,6],[0,4,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32,64]
def s2_QM:List Nat:=[1,16,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 7 8 0x1249 0x7fff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

def s3_T:Nat:=0x2c2c2c2c2c2c2c2c
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[2,3,5],[0,1,4,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32]
def s3_QM:List Nat:=[1,2,16,64,0x80]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 31 32 0x421 0x7fff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [63]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 4:=lowSearch s3_B s3_l_3 (by decide+kernel)

def s4_T:Nat:=0xe8e8e8e8e8e8e8e8
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[3,5,6,7],[0,1,2,4])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[8,32,64,0x80]
def s4_QM:List Nat:=[1,2,4,16]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 15 16 0x1111 0xffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [63]
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nx:=[]) (s4h 0 3 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 4:=lowSearch s4_B s4_l_3 (by decide+kernel)

def s5_T:Nat:=0x2e2e2e2e2e2e2e2e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2,3,5],[0,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,32]
def s5_QM:List Nat:=[1,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 15 16 0x1111 0xffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [63]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 3:=lowSearch s5_B s5_l_2 (by decide+kernel)

def s6_T:Nat:=0x2ce82ce82ce82ce8
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_5:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s6_B s2_B s2_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
 · exact s6_s_5
def s6_C:=uC [0x28040060080080006]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[3,5,6,7,10,11,13],[0,1,2,4,8,9,12,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[8,32,64,0x80,0x400,0x800,0x2000]
def s6_QM:List Nat:=[1,2,4,16,0x100,0x200,0x1000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 6 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65538,4)) else (bif bt v 3 then (8,4) else (7,4))) else (bif bt v 2 then (65537,3) else (6,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_4:=s6s 1 [0x21b843bd]
theorem s6_l_4:LevelN true s6_T 4 s6_d_4:=levelStep_fast (nx:=[]) (s6h 0 9 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl (by decide+kernel)
def s6_x_4:=toC256 s6_d_4
def s6_d_5:=s6s 4 [0xf0090f7c021df]
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nx:=s6_x_4) (s6h 22 9 [0x2398d8a033217c865d]) s6_cfg s6_l_4 rfl (by decide+kernel)
def s6_x_5:=toC256 s6_d_5
def s6_d_6:=s6s 1 [0x7f]
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nx:=s6_x_5) (s6h 15 9 [0x48b8a6945cb]) s6_cfg s6_l_5 rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 7:=lowSearch s6_B s6_l_6 (by decide+kernel)

def s7_T:Nat:=0x9898989898989898
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[3,4,7],[0,1,2,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,16,0x80]
def s7_QM:List Nat:=[1,2,4,32,64]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 31 32 0x421 0x7fff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [63]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0x2828282828282828
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[3,5],[0,1,2,4,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,32]
def s8_QM:List Nat:=[1,2,4,16,64,0x80]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 63 64 65 0xfff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [63]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide+kernel)

def s9_T:Nat:=0xacacacacacacacac
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[2,3,5,7],[0,1,4,6])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32,0x80]
def s9_QM:List Nat:=[1,2,16,64]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 15 16 0x1111 0xffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [63]
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 3:=lowSearch s9_B s9_l_2 (by decide+kernel)

def s10_T:Nat:=0x98f098f098f098f0
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s10_B s7_B s7_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s10_B s8_B s8_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s10_B s9_B s9_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xcccccccccccccccc,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
def s10_C:=uC [0x60080080004]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[16,32,64,0x80,0x800,0x1000,0x8000]
def s10_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x2000,0x4000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65539,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 1 [0xd9f]
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nx:=[]) (s10h 1 7 [2]) s10_cfg (LevelN_nil true s10_T 3) rfl (by decide+kernel)
def s10_x_4:=toC256 s10_d_4
def s10_d_5:=s10s 1 [0x7f]
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nx:=s10_x_4) (s10h 6 7 [0x15f3]) s10_cfg s10_l_4 rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 6:=lowSearch s10_B s10_l_5 (by decide+kernel)

def s11_T:Nat:=0x22a022a022a022a
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,3,11)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true):=mkSlice (w:=1) s11_B s4_B s4_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[1,3,5,9],[0,2,4,6,7,8,10,11,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,32,0x200]
def s11_QM:List Nat:=[1,4,16,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_4:=s11s 1 [0x7f]
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 5:=lowSearch s11_B s11_l_4 (by decide+kernel)

def s12_T:Nat:=0x88b888b888b888b8
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s12_B s5_B s5_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s12_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x83809f8083809f80
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,10,26)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xf0000000f000,3,[0,1],true):=mkSlice (w:=12) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0x5555555555555555,5,[3,1,2,4],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xf0f00000f0f0,4,[0,1,3],false):=mkSlice (w:=4) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xaa000000aa000000,3,[1,2],true):=mkSlice (w:=25) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0x5500550055005500,4,[1,2,4],true):=mkSlice (w:=8) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0xcc00cc00cc00cc00,3,[4,2,0],true):=mkSlice (w:=10) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0xcccc0000cccc,3,[0,3,2],false):=mkSlice (w:=2) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,7,[4,2,1,0],true):=mkSlice (w:=8) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0xaaaa0000aaaa,3,[1,3,2],false):=mkSlice (w:=1) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0xffff0000ffff,6,[0,1,3,2],false):=mkSlice (w:=0) s13_B s10_B s10_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xf0000000f000,3,[0,1],true),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x5555555555555555,5,[3,1,2,4],false),(0xf0f00000f0f0,4,[0,1,3],false),(0xaa000000aa000000,3,[1,2],true),(0x5500550055005500,4,[1,2,4],true),(0xff000000ff000000,4,[1,2,0],true),(0xf000f000f000f000,4,[4,0,1],true),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xcc00cc00cc00cc00,3,[4,2,0],true),(0xcccc0000cccc,3,[0,3,2],false),(0xff00ff00ff00ff00,7,[4,2,1,0],true),(0xaaaa0000aaaa,3,[1,3,2],false),(0xffff0000ffff,6,[0,1,3,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
 · exact s13_s_6
 · exact s13_s_7
 · exact s13_s_8
 · exact s13_s_9
 · exact s13_s_10
 · exact s13_s_11
 · exact s13_s_12
 · exact s13_s_13
 · exact s13_s_14
def s13_C:=uC [0xc310c08021c0304188600888220c01c0346108608210c0160280480800e018028040060080080015]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[7,8,9,10,11,12,15,23,24,25,31],[0,1,2,3,4,5,6,13,14,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[0x80,0x100,0x200,0x400,0x800,0x1000,0x8000,0x800000,0x1000000,0x2000000,0x80000000]
def s13_QM:List Nat:=[1,2,4,8,16,32,64,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s13_C16:=toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 21 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (106,9) else (103,9)) else (bif bt v 8 then (94,9) else (71,9))) else (bif bt v 7 then (65540,8) else (112,8))) else (bif bt v 6 then (bif bt v 7 then (52,8) else (46,8)) else (bif bt v 7 then (30,8) else (24,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (19,8) else (18,8)) else (65538,7)) else (bif bt v 6 then (17,7) else (14,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (12,7) else (9,7)) else (11,6)) else (bif bt v 5 then (8,6) else (7,6)))) else (bif bt v 3 then (bif bt v 4 then (65539,5) else (2,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65541,4)) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in5 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 2 [0x32186fa0d1d5881327e1]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 24 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
def s13_x_3:=toC256 s13_d_3
abbrev s13L4:=LevelN true s13_T 4
theorem s13g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 3 21 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s13_PM s13_QM s13_C16 s13_x_3 Wp hs=true):s13L4 Wp:=levelStep_fast (nx:=s13_x_3) hs s13_cfg s13_l_3 rfl h
def s13d4_0:=s13s 40 [0xa68adb2a133f9929dcb19254d1433bb65630d1d143099635924ad0f788d2b23a5a2b71037cf8353fd89facfca143087633f9810e1be2fa7ca4eed350eb09964a3aa10f10f988a184ca0f0870eb59437d5a56a3ee9c84c99cacc37d2d12f09943d0e4acd358c147874ab59151f10be507724d8be55b17e3d2f743490ad5ac5ebd,0x280aca132]
set_option maxHeartbeats 0 in
theorem s13l4_0:s13L4 s13d4_0:=s13g4 (s13h 7 24 [0xfdc8f81]) (by decide+kernel)
def s13d4_1:=s13s 32 [0xef635d0b8439dfa962b677a85e354d2d8b8d348d147c67a9e3355677a938ad898b16c9a1328f8cb1eb2584ca0d3d056d40d1f1922f0873b953c638bcbdd4e69a85f6559a5b056d8d1f709965318a668ea875b523ee83aa13295bc0f743b69590c5d881326967cd]
set_option maxHeartbeats 0 in
theorem s13l4_1:s13L4 s13d4_1:=s13g4 (s13h 10 25 [0x7c7c073b839]) (by decide+kernel)
def s13_d_4:=(s13d4_0++s13d4_1)
theorem s13_l_4:s13L4 s13_d_4:=(LA s13l4_0 s13l4_1)
def s13_x_4:=toC256 s13_d_4
abbrev s13L5:=LevelN true s13_T 5
theorem s13g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 4 21 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s13_PM s13_QM s13_C16 s13_x_4 Wp hs=true):s13L5 Wp:=levelStep_fast (nx:=s13_x_4) hs s13_cfg s13_l_4 rfl h
def s13d5_0:=s13s 40 [0x6f875a5bf9021d7646281d62fa9e8439ecad43ad3d0995786f88ea5af9021cee567113d099578fba159ae4f5f1097843a3e1d6487223a9e9a4b22a7dc3492f957c6f8fc70c2655f1ba3f3498881c317d5ec6d88d90fcadc21db30995797ba1a497a386d9f1f7287a3d7c810eb723141c320ad0eb7d]
set_option maxHeartbeats 0 in
theorem s13l5_0:s13L5 s13d5_0:=s13g5 (s13h 69 24 [0xcfb0f710416715ee80c050158540f23ed16525bf27d5473ee479fbf0822b92acae8947c9c8fa262]) (by decide+kernel)
def s13d5_1:=s13s 40 [0x1f741d50874ed93d7a1eeb56475eba15b087675d04cada10ff99a97bb13fd89facfca1430876753fd13f53d38c94cfcc0870df55bf9810f11b97ba286bd0df17d45bf9810f11792b517d4f42655e69a85f69efe6043875b6a3ee83ab113dfc428610e8ffe40870df6f]
set_option maxHeartbeats 0 in
theorem s13l5_1:s13L5 s13d5_1:=s13g5 (s13h 133 40 [0xec2676fc3bf31766fdf88a1354094d51654ae90cff722a4c2152375142a0214ea901950d2faf5469557bcfce4abe6aab399ed1cf0bdd212150d7b8520289502a46a8a908a10f0ed2fbac721de7]) (by decide+kernel)
def s13d5_2:=s13s 40 [0x2829e1a7a86e132979a7a0ada7c2655e86e7829eb2597c21d40d0132215f1e23ffc42ee10ebb8ef11da3f6510875db85ee772af8eb11d20eec7e5f7f9771ce3f2f75b9a6a17d843aee3944718fc8c4265178ad843b3ae82656d0875d7f3021c7dd5cc70b3bf9810e1d6bc8ea8fba7a1d6132978fbfe7b]
set_option maxHeartbeats 0 in
theorem s13l5_2:s13L5 s13d5_2:=s13g5 (s13h 59 68 [0xa4a13cd415ee4339814840abbb2d6e03a3d20a81286a0662a7f49514c21d84de86b4c]) (by decide+kernel)
def s13d5_3:=s13s 40 [0xe0989dfa381ee876af68ef56f1fe97898ab62b656e10e7c5ce24a57bcf34b48fd57b29a3d40523ed23e523dd23d52f2b708769de0439a7b1ecaaaf79edde2b6c34b6329a9e132a02a9c56d5708709969c56cbff914142652f64d2f843c79a5e69e82b69f0993c36f]
set_option maxHeartbeats 0 in
theorem s13l5_3:s13L5 s13d5_3:=s13g5 (s13h 56 85 [0x2f07d8dc0e6838dcee9157502ea4969cd6e7bcef39a4ccdf78714bef7f79de634ce80ac3486ce16f3c]) (by decide+kernel)
def s13d5_4:=s13s 1 [0x1313bf6b]
set_option maxHeartbeats 0 in
theorem s13l5_4:s13L5 s13d5_4:=s13g5 (s13h 3 24 [0x2f07]) (by decide+kernel)
def s13_d_5:=((s13d5_0++s13d5_1)++(s13d5_2++(s13d5_3++s13d5_4)))
theorem s13_l_5:s13L5 s13_d_5:=(LA (LA s13l5_0 s13l5_1) (LA s13l5_2 (LA s13l5_3 s13l5_4)))
def s13_x_5:=toC256 s13_d_5
abbrev s13L6:=LevelN true s13_T 6
theorem s13g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 5 21 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s13_PM s13_QM s13_C16 s13_x_5 Wp hs=true):s13L6 Wp:=levelStep_fast (nx:=s13_x_5) hs s13_cfg s13_l_5 rfl h
def s13d6_0:=s13s 40 [0x43af48451ee8a1af437d5a2fa856abdfc810ebf2313ebf5881d6bd1431f0df2f17d056a1f91f215ba043afe208eaf4acc1f2043afc3ad047572f44bc7d0e41a483e40873f8e1c44f7f23e42b740875f918a075a0e1b65e856bf]
set_option maxHeartbeats 0 in
theorem s13l6_0:s13L6 s13d6_0:=s13g6 (s13h 405 24 [0x388415d1625ba2c587b17da2ba4a8489e914d9e8ce9128afc338b8e1be841a16b1f7cd428d518a3c3dd2359511108705f4244073509ea4dd23d2b9d8842d73ae085f0342414fab3eeb820d40d4a59f281e19ca4388223b467dd5020d5155ad73b546742a884bd850ba959f62aa040f99d09d0ba08e5745088263e88b5ce8480a,0x8a4cd169517dc523a9bea05e6d042b339a142a02116c7544c24f51672664b495089f7f6895094e84fa64b414a3575955e2afb12028d412759558bea0901ad96a842fb862065d94b8a831b9476201ca3759d1995d425]) (by decide+kernel)
def s13d6_1:=s13s 40 [0x94bf2b75b9a797c21d9557ed3df15b0875fb4132af7eff914150f0d10dc821cf051f9021c4211981770ca20bdc1a682fb0fc446210e9ffe408741f741d55efe40870eb41f703aa0bf432b890312023f38928a27e7d]
set_option maxHeartbeats 0 in
theorem s13l6_1:s13L6 s13d6_1:=s13g6 (s13h 408 52 [0x3a6da3f3f80df806cc7e843e1f88073c039601c71fa011b00dd806bc97c01bf00dd90fad63808bbffff04036e4b4be380d9806bc0226ffffc3f80d197bf16c01a72011b6c7f80cd81003467f808b8947122505ec5da97ea4fa00cd8044c09710957802b604201976c01936c4031e480055c17f016b00a98fe029601375fd08a,0x23b7740115808dc0466022f4e808ac044e0223067403dc2fd0085cb84f05810f962c084c040e09e371004365e7df89010b8084cdc0083cb9e2d89f45810587810381788178040601ff0900f3807ecb80ebb614d07820078c024e5826e003ee40b803de01df3701f3003ae01230807bc807ac97420079c03c601df003b60075c0,0x3d80aec056e025b0010f8074c039601a700c1804ac01c625d529a056602af015580a9c0151936814f80a6c052e0293013180a3c051602870141809fc04f60277012d8098c00e3805fc04ae0243011d808bc04e6026f0135936ec1e04ce0263028d025f012d8feff3c025777023f20253012782ff4049602470121a7023f227a0,0xadc0057e028f016780b2c2e4f400a2c050e07804969e046e3bc581418ef02c703f620097cbbc062db00b0c013380afc013f809ddde04be02670039e0187012380233001]) (by decide+kernel)
def s13d6_2:=s13s 17 [0x7ed0fcfdfb1313f90f028a7aa0e03dc19652434fff9f2dca1c4859ec848fc8389051e8439c7f]
set_option maxHeartbeats 0 in
theorem s13l6_2:s13L6 s13d6_2:=s13g6 (s13h 41 174 [0x35e01718d7805be02db32f07df805ae02d3085e5682e85afb00b3cbec44bc4220f]) (by decide+kernel)
def s13_d_6:=(s13d6_0++(s13d6_1++s13d6_2))
theorem s13_l_6:s13L6 s13_d_6:=(LA s13l6_0 (LA s13l6_1 s13l6_2))
def s13_x_6:=toC256 s13_d_6
def s13_d_7:=s13s 20 [0x2443a0704a1f83e056e021c0804627efe8758202444fdfd8804742e03861b3f]
set_option maxHeartbeats 0 in
theorem s13_l_7:LevelN true s13_T 7 s13_d_7:=levelStep_fast (nx:=s13_x_6) (s13h 353 24 [0x1bc86b346a569aaea9377d49ea3ba97586b4d77b034214510acec58e040c11031bdb9098d67a210df484743cd2fbbe6042227bbe875768e211ec4634d46857a2bc3113118556a11eaaef9a0434d034670314293d4deb0ac2243a846899a28e04421097407857269bd615ce0442438774acae95ca2ca21085ca9333162e702212,0x1af0cf618af1bd0f54ac347020bc6fb44da16de63d2557e88404a4b49e98d41a5cd45a9b461ae360e94756cd9a3d65cd58749693d5a444b2b5cafc4d97b3e5ed0a0846f2b6a2916458ef5797bb0c5c2ca9]) s13_cfg s13_l_6 rfl (by decide+kernel)
def s13_x_7:=toC256 s13_d_7
def s13_d_8:=s13s 1 [0xff]
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nx:=s13_x_7) (s13h 17 24 [0x30303336fc533333]) s13_cfg s13_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 9:=lowSearch s13_B s13_l_8 (by decide+kernel)

def s14_T:Nat:=0x1a1a1a1a1a1a1a1a
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[1,3,4],[0,2,5,6,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,16]
def s14_QM:List Nat:=[1,4,32,64,0x80]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 31 32 0x421 0x7fff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [63]
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 4:=lowSearch s14_B s14_l_3 (by decide+kernel)

def s15_T:Nat:=0x1ad01ad01ad01ad0
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,3,[3,0,1],true):=mkSlice (w:=4) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,4,[1,3,2],false):=mkSlice (w:=1) s15_B s3_B s3_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s15_B s3_B s3_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0x3333333333333333,4,[3,2,0],false):=mkSlice (w:=0) s15_B s3_B s3_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0x3300330033003300,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,3,[3,0,1],true),(0xaaaaaaaaaaaaaaaa,4,[1,3,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x3333333333333333,4,[3,2,0],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
def s15_C:=uC [0x18028040060080080007]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[16,64,0x80,0x200,0x800,0x1000]
def s15_QM:List Nat:=[1,2,4,8,32,0x100,0x400,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 7 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65544,5) else (65540,5)) else (bif bt v 4 then (65538,5) else (10,5))) else (bif bt v 3 then (65541,4) else (65539,4))) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 10 [0x3a40c98ffe3bf8393c2e40eb8f843ad8e88ba1be0bfdf]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=[]) (s15h 2 10 [60]) s15_cfg (LevelN_nil true s15_T 3) rfl (by decide+kernel)
def s15_x_4:=toC256 s15_d_4
def s15_d_5:=s15s 7 [0x60f87ff0087363810111f]
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nx:=s15_x_4) (s15h 58 10 [0x1b9189043615a785e441d82647731c2e534465f2192]) s15_cfg s15_l_4 rfl (by decide+kernel)
def s15_x_5:=toC256 s15_d_5
def s15_d_6:=s15s 1 [0x7f]
theorem s15_l_6:LevelN true s15_T 6 s15_d_6:=levelStep_fast (nx:=s15_x_5) (s15h 10 10 [0x3e26263f]) s15_cfg s15_l_5 rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 7:=lowSearch s15_B s15_l_6 (by decide+kernel)

def s16_T:Nat:=0x98b098b098b098b0
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s16_B s9_B s9_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[16,32,0x80,0x800,0x1000,0x8000]
def s16_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 2 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (0,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 2 [0x1724e39b2d]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 5 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
def s16_x_3:=toC256 s16_d_3
def s16_d_4:=s16s 3 [0x387ae0d9f]
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nx:=s16_x_3) (s16h 4 5 [95]) s16_cfg s16_l_3 rfl (by decide+kernel)
def s16_x_4:=toC256 s16_d_4
def s16_d_5:=s16s 1 [0x7f]
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nx:=s16_x_4) (s16h 5 5 [73]) s16_cfg s16_l_4 rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 6:=lowSearch s16_B s16_l_5 (by decide+kernel)

def s17_T:Nat:=0xaac8aac8aac8aac8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
def s17_Z:List SliceD:=[]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=fun _ h=>by cases h
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide+kernel)
def s17_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000,0x8000]
def s17_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [0x7f]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=[]) (s17h 0 3 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 4:=lowSearch s17_B s17_l_3 (by decide+kernel)

def s18_T:Nat:=0x88f088f088f088f0
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s18_B s9_B s9_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s18_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [0x7f]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0x98b8d83098b8d830
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,10,11),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s19_B s7_B s7_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xf0000000f0000000,3,[0,1],true):=mkSlice (w:=28) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xaaaa0000aaaa,4,[1,3,2],false):=mkSlice (w:=1) s19_B s7_B s7_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xa0a00000a0a0,3,[1,3],true):=mkSlice (w:=5) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xa0a0a0a0a0a0a0a0,4,[3,4,1],true):=mkSlice (w:=5) s19_B s14_B s14_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xcccccccccccccccc,4,[0,3,2,4],false):=mkSlice (w:=2) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xaa00aa00aa00aa,3,[4,2,1],false):=mkSlice (w:=1) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xff000000ff0000,3,[0,2,1],false):=mkSlice (w:=16) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false):=mkSlice (w:=6) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s19_B s3_B s3_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,4,2,1],false):=mkSlice (w:=0) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0xff000000ff00,3,[1,2,0],false):=mkSlice (w:=8) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0xf0f00000f0f00000,4,[3,1,0],true):=mkSlice (w:=20) s19_B s3_B s3_L (by decide+kernel)
theorem s19_s_13:SliceProp true s19_R s19_T (0xffff0000ffff,6,[3,1,2,0],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_14:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,7,[3,4,1,0],true):=mkSlice (w:=4) s19_B s15_B s15_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xff000000ff000000,4,[0,1,2],false),(0xf0000000f0000000,3,[0,1],true),(0xaaaa0000aaaa,4,[1,3,2],false),(0xa0a00000a0a0,3,[1,3],true),(0xa0a0a0a0a0a0a0a0,4,[3,4,1],true),(0xcccccccccccccccc,4,[0,3,2,4],false),(0xaa00aa00aa00aa,3,[4,2,1],false),(0xff000000ff0000,3,[0,2,1],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0xf000f000f000f000,4,[4,0,1],true),(0xff00ff00ff00ff,4,[0,4,2,1],false),(0xff000000ff00,3,[1,2,0],false),(0xf0f00000f0f00000,4,[3,1,0],true),(0xffff0000ffff,6,[3,1,2,0],false),(0xf0f0f0f0f0f0f0f0,7,[3,4,1,0],true)]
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
def s19_C:=uC [0x11318041a30020083804c62d070098c420e19310241c3262008384108708008220e19010041c20e43844c601070c010d18818041c20443841c6210700e08221a3164382008688010e18021c3104380680c0160280480800e018028040060080080024]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[4,5,11,12,14,15,19,20,21,23,27,28,31],[0,1,2,3,6,7,8,9,10,13,16,17,18,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,32,0x800,0x1000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x80000000]
def s19_QM:List Nat:=[1,2,4,8,64,0x80,0x100,0x200,0x400,0x2000,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 36 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (143,10) else (139,10)) else (65538,9)) else (bif bt v 8 then (146,9) else (145,9))) else (bif bt v 7 then (65540,8) else (41,8))) else (bif bt v 6 then (bif bt v 7 then (39,8) else (6,8)) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (7,7)) else (bif bt v 6 then (5,7) else (3,7)))) else (bif bt v 4 then (bif bt v 5 then (65543,6) else (65539,6)) else (bif bt v 5 then (13,6) else (11,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (10,6) else (9,6)) else (8,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (bif bt v 3 then (65536,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (1,3)) else (0,2)))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_2:=s19s 1 [0xca91ab63e]
theorem s19_l_2:LevelN true s19_T 2 s19_d_2:=levelStep_fast (nx:=[]) (s19h 0 39 [0]) s19_cfg (LevelN_nil true s19_T 1) rfl (by decide+kernel)
def s19_x_2:=toC256 s19_d_2
def s19_d_3:=s19s 6 [0x6548d5038e3c564246be182465530e3e8111f34299b05cf84e]
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nx:=s19_x_2) (s19h 2 39 [0x175]) s19_cfg s19_l_2 rfl (by decide+kernel)
def s19_x_3:=toC256 s19_d_3
abbrev s19L4:=LevelN true s19_T 4
theorem s19g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 3 36 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_x_3 Wp hs=true):s19L4 Wp:=levelStep_fast (nx:=s19_x_3) hs s19_cfg s19_l_3 rfl h
def s19d4_0:=s19s 40 [0x6630dd984e30d1954ca4c47db2d23997d2d303423543a9bc3891951cc14604bb4a7189995f0c24d2b2eb196db10836099aaa17224ecc44cd591fb0b956239b2849f0d4ca169791b178b3ad4c050f2504cd2465245d2f22ab59130ad45ca24b52b96cd2a1ead54252e3f2b53c7412f0ad57]
set_option maxHeartbeats 0 in
theorem s19l4_0:s19L4 s19d4_0:=s19g4 (s19h 11 39 [0x1fa9686efa9f9efaa]) (by decide+kernel)
def s19d4_1:=s19s 39 [0x6635ac9483e3f2d54c8b8fcb949144a4ea1e71171c78a93c9395c8d7c20f1954c38f8391a9241e32a3820cf83c9293caee48d1711f423749fc2931261e4856a46a1728b8e91f44e107e1470b92b95d893a3646e6b1fb2bb46ca256a6068e8ca8e64a70d50b911df07c94655435273c54cc65532e3e4e4743e32a57293b63c573,0x125637167]
set_option maxHeartbeats 0 in
theorem s19l4_1:s19L4 s19d4_1:=s19g4 (s19h 15 43 [0x1bc75b4b434fd40f4df05]) (by decide+kernel)
def s19_d_4:=(s19d4_0++s19d4_1)
theorem s19_l_4:s19L4 s19_d_4:=(LA s19l4_0 s19l4_1)
def s19_x_4:=toC256 s19_d_4
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 36 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nx:=s19_x_4) hs s19_cfg s19_l_4 rfl h
def s19d5_0:=s19s 40 [0x882252979e3a7d42d6e24e7b6c893d28812eb77ae71252dd325c26d3c20fea124c883924dd24d524cd24c524bd24b519953738c4ccb9e5b073070db36a8868cce860a8a22888282525bb32a82b5736a206d93d0ad5c9b897b65f]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 49 39 [0x2cfba082a2273073082abcae513f15054c5440fd4c735454545c77d4]) (by decide+kernel)
def s19d5_1:=s19s 40 [0x602d93f27e1fa6f0cd8caadcf251f1fd4cc6cf2ce33b27a9e94604bb5a718999df0c24d6841b04cc733ae82e5b512760fd8e6e44cd3e172b71fb5dbed2b96c8d21eaf64ed6e16ed93d4c9ff0978e6cb6982a88a5f272b71ff5ea84a7c7e53d4411cd8f96a61294fa85b7]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 78 55 [0x18c2e86a55d10c6136a56d56d5a8eb69aeaaead46cede999af3218730d2d14e76d17a1c7cd14b5ba2208b440ded4af4fc50d4bb5]) (by decide+kernel)
def s19d5_2:=s19s 40 [0x2669f0b91274dca204babc20d04ccbe3f61728dc2dce33a32ab71ff5e9e4a7c7e53d38ae8ef0d685c88ea6aa1be12f11f5d8b3ae5eb3687e9bc33632ab71334f85cadc49d727699057440d3f282372b9388f68c1ce23e573e12f1951c35ba898fc47d0f35762ced97acbe19ac3f0b76334b6387dd]
set_option maxHeartbeats 0 in
theorem s19l5_2:s19L5 s19d5_2:=s19g5 (s19h 74 77 [0xa29d0604292881ec4a7f2e088316aea96a969a56dd613483577aaff69b65aed6b4b0d137aa53d1ecce135414]) (by decide+kernel)
def s19d5_3:=s19s 40 [0xe226449f70beceed37515389f7145543d1b92c8a7a635147c47d08dc72bcc0c3446a8fa6f0c78caa9e52d2f4c4921c107e0f8f68aec723e51025d4e711325fc21253ca4a32ea4a3a32da6e99571de1a708341330b945ce2264945494340831275f]
set_option maxHeartbeats 0 in
theorem s19l5_3:s19L5 s19d5_3:=s19g5 (s19h 137 92 [0x101035251105de873e91a47245323dda55f0d2d450c91ebd149346a86a92c8f0ed695afab555aa646a9dbd40a0ca2df87f213bdd41810347448708bba877676a9b439165c422f8d8a8b0a83a1820dd8aae3683214255df62]) (by decide+kernel)
def s19d5_4:=s19s 30 [0x78a6ecf2254c4a886771fb3aa4a7a4a690b3b35af59d47ecc2710f11f423709b404babce2262f9e7f84bc654ae9887fd9cd19c43e993a512b54c3f29f707e4a256ed3379bdf6921f96f]
set_option maxHeartbeats 0 in
theorem s19l5_4:s19L5 s19d5_4:=s19g5 (s19h 55 111 [0x17235164db7894424b887b51361ef793a8727c94ed7bc3451d31a2603451d2fa1e05ad45]) (by decide+kernel)
def s19_d_5:=((s19d5_0++s19d5_1)++(s19d5_2++(s19d5_3++s19d5_4)))
theorem s19_l_5:s19L5 s19_d_5:=(LA (LA s19l5_0 s19l5_1) (LA s19l5_2 (LA s19l5_3 s19l5_4)))
def s19_x_5:=toC256 s19_d_5
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 36 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s19_PM s19_QM s19_C16 s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nx:=s19_x_5) hs s19_cfg s19_l_5 rfl h
def s19d6_0:=s19s 40 [0x34f7c4bd723420692b2b919ecfe55c7e5543de5723f385f1c3f0828812ebf7be71252fd327c26d3c20fea125f9e5af722fdfe8e5f8e1af510d199db23460a8a228882d91c6c252bf682b4eeff5b2e7f]
set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 360 39 [0xf15b3c22ab39d3798ecf9579ec4e8c4f66d7e1f5361186413a89bdde2ae5e2d50bf09530366661a3151557a2472fd230ac869e6bcae510e41398eaf09a12aca2a8129c766852698508da86ce9f33c2b54fa4e55edacea27396a3c32c2cfec115865c659b9d50e5f8c4cccccccae030cc13615338d53330f4740d6515051d28aa,0x45adf5c9ebb075beb0418b76ab10b67ebdacff7a9d6973fb1250476d20497d08688e7ab9d264bfd89e9382c49703c5ec7059a37862bfa94ed3230de2eea8a3db0c46e6e0c2c41fdb1d0b60c2c4c0fae30c8e657b26382d5d2f6bd043b853665a0e5]) (by decide+kernel)
def s19d6_1:=s19s 40 [0x28a89631fa64f92c8af35112c27f2be3f2ba256c7e51025d5e711327fc212378e0834684cc727dc1c172b7707093a343f6393f389ff083fabf1c23abd50d028812ebf7be717e993fe10926441cbf11d5e8aeae5f]
set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 465 133 [0x6c4f1b147809a90266409891f569efe2d763d7c376025e440f9ffff404b4af025644d5809494049c91c917f13f80484af4b46ccda3b3ff40897c5ab26d02a7023a561bd011b20464a589d93d763c70dd96813feb82283887a02b7ff78ac08a95edf1c2df441fe3680899022257810f2b9e25af4e2c11b1c5185613c5de3a402b,0x44380a5912f8813f204d487680b394a93602ca412438400a490404f481332d8163205848015f280ae94015b280ac99c420242550e4d84b8055c81552054c81513d708053c814d3d88b014b2201492013b204c4b6bae1040a39028a52bbc01432840a0911ab4e2116027e409e90276756ed70458139204dc8840f42872706fc5a,0xf4b8a9d780ac02fe404402fa56202fe55f8d817d281b27ae0eb8da57e24b89091bb09bc0058c938139280bd912002f2570e6100b095d81372b97f3b802be4085dc028e568100bb9ec0b8902d65704f602ba40a795f028a56e70175205cca02e24fe7f01692056c814d22c0b791271016d205ac820fed0600ac9c985836802d2,0x61482067030640c0914209e]) (by decide+kernel)
def s19d6_2:=s19s 37 [0x47c1e6809312d208dcfe59c3fa2ce3f0b74669389f0b70cfa3f28812eaf38899068c26d1a30109b4f9e78fd327c26fc2bc654dc7fcfcf2407f5327e5943fa3f23f388993e3fa44826d5e881a682fb1f9e59c5f]
set_option maxHeartbeats 0 in
theorem s19l6_2:s19L6 s19d6_2:=s19g6 (s19h 374 194 [0x1b278b6bc385a42081b530d4596eb0789b2cb7015a168e693b061d17cd0dc3037de5a84b7e4ead4de1e691a9ebf9479bee4a666e5a6e2d8bccbbd84816bbc5008696aef60495b553acbf795747397ac622d5f8636e21367f616dba044149655ee8b6def4ae5d5eb0e66201c1b297736fd610884a3dc127bf12bf0d20a580455a,0x2bd5c11404426d5766ca3bc11082055797086fc4daf78840228ac23451a2199b8932acd8125c31370cd181b84ed830a55e1d0f62c27d6903fc4a022d1f462cb8973fe121258ba30f75c3577137da8616e0a183b8d82200ded707041d9e183bbef68307748c3dc71105a2bec10e8]) (by decide+kernel)
def s19_d_6:=(s19d6_0++(s19d6_1++s19d6_2))
theorem s19_l_6:s19L6 s19_d_6:=(LA s19l6_0 (LA s19l6_1 s19l6_2))
def s19_x_6:=toC256 s19_d_6
def s19_d_7:=s19s 20 [0x14012e7eef9c128fd30f84d8f007f41202011883cb1904b581c04742e03861b3f]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nx:=s19_x_6) (s19h 407 39 [0x415c1e66cfa4b19f27c42c293db9ba704aff11824a85382ff193088d1ae20c2f32032f650f81a04620a15288a3d67ab826640afcd2d86599e3ea18cf0e863318d969d08546da95a81415eb9232348c54ab57b835ea27dbe7d5095188603cd6cb0b6c7f6f8943e851e62a2ab6d78b376a30330cc30d5eefa8a2a5315332f849e3,0x6687d7621656b253118a354461f4f93bca9e6d0ae0e6146ed9ae79a86a9907cc9fe1f1de54f205173cb87c1445aa58f6377496df8e58f9bc970bad4f230484851457510c083ceb8e5858d0c7d431fcb1d76e8efc0a55c9edbfcb33994663a1e97945738e51287d4d197541348b2e2e1050a944745568c0fcf8c59]) s19_cfg s19_l_6 rfl (by decide+kernel)
def s19_x_7:=toC256 s19_d_7
def s19_d_8:=s19s 1 [0xff]
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nx:=s19_x_7) (s19h 16 39 [0x606619867ccc9e33]) s19_cfg s19_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 9:=lowSearch s19_B s19_l_8 (by decide+kernel)

def s20_T:Nat:=0x2efa2efa2efa2efa
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s20_B s1_B s1_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s20_B s5_B s5_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def s20_QM:List Nat:=[1,4,0x100,0x1000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 3 63 64 0x41041041041041 0xfffffffffffffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 2 [0x1f12c4ac939]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=[]) (s20h 0 6 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl (by decide+kernel)
def s20_x_3:=toC256 s20_d_3
def s20_d_4:=s20s 3 [0x307c3e49b]
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nx:=s20_x_3) (s20h 3 6 [19]) s20_cfg s20_l_3 rfl (by decide+kernel)
def s20_x_4:=toC256 s20_d_4
def s20_d_5:=s20s 1 [0x7f]
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nx:=s20_x_4) (s20h 3 6 [35]) s20_cfg s20_l_4 rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 6:=lowSearch s20_B s20_l_5 (by decide+kernel)

def s21_T:Nat:=0xaf80af80af80af8
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s21_B s3_B s3_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[8,16,32,64,0x80,0x200,0x800]
def s21_QM:List Nat:=[1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [0x7f]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 5:=lowSearch s21_B s21_l_4 (by decide+kernel)

def s22_T:Nat:=0x2eee2eee2eee2eee
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s22_B s5_B s5_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s22_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 63 64 0x41041041041041 0xfffffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [0x7f]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0x8a808a808a808a8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
def s23_Z:List SliceD:=[]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=fun _ h=>by cases h
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide+kernel)
def s23_PM:List Nat:=[8,32,0x80,0x800]
def s23_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [0x7f]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 3 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 4:=lowSearch s23_B s23_l_3 (by decide+kernel)

def s24_T:Nat:=0xacaf8c80acaf8c8
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,1,17)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s24_B s5_B s5_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xff000000ff0000,3,[1,0,2],false):=mkSlice (w:=16) s24_B s9_B s9_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s24_B s3_B s3_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_4:SliceProp true s24_R s24_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s24_B s1_B s1_L (by decide+kernel)
theorem s24_s_5:SliceProp true s24_R s24_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s24_B s5_B s5_L (by decide+kernel)
theorem s24_s_6:SliceProp true s24_R s24_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s24_B s21_B s21_L (by decide+kernel)
theorem s24_s_7:SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[1,0,4,2],false):=mkSlice (w:=0) s24_B s17_B s17_L (by decide+kernel)
theorem s24_s_8:SliceProp true s24_R s24_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s24_B s3_B s3_L (by decide+kernel)
theorem s24_s_9:SliceProp true s24_R s24_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s24_B s5_B s5_L (by decide+kernel)
theorem s24_s_10:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false):=mkSlice (w:=1) s24_B s20_B s20_L (by decide+kernel)
theorem s24_s_11:SliceProp true s24_R s24_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s24_B s5_B s5_L (by decide+kernel)
theorem s24_s_12:SliceProp true s24_R s24_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s24_B s22_B s22_L (by decide+kernel)
theorem s24_s_13:SliceProp true s24_R s24_T (0x5555555555555555,4,[2,1,3,4],false):=mkSlice (w:=0) s24_B s23_B s23_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0xff000000ff0000,3,[1,0,2],false),(0x3300330033003300,4,[0,2,4],false),(0x2200220022002200,3,[2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x5050505050505050,3,[1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xff00ff00ff00ff,4,[1,0,4,2],false),(0x2222222222222222,4,[3,4,2],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,4,2],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x5555555555555555,4,[2,1,3,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
 · exact s24_s_4
 · exact s24_s_5
 · exact s24_s_6
 · exact s24_s_7
 · exact s24_s_8
 · exact s24_s_9
 · exact s24_s_10
 · exact s24_s_11
 · exact s24_s_12
 · exact s24_s_13
def s24_C:=uC [0x3103088280446110500d18b2143104280500c0163084280480800e018028040060080080013]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[3,6,7,11,12,13,14,15,17,19,22,23,25,27],[0,1,2,4,5,8,9,10,16,18,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000]
def s24_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s24_C16:=toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 19 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (65538,7)) else (14,6)) else (65539,5)) else (bif bt v 4 then (15,5) else (8,5))) else (bif bt v 3 then (65544,4) else (65541,4))) else (bif bt v 2 then (65542,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s24s:=Packed.states g_in5 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 13 [0x12e22f1475a884a722a6122c95a0d5f1d27a2b915156b40905acb787b2daa1d774b3f9079]
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nx:=[]) (s24h 2 22 [54]) s24_cfg (LevelN_nil true s24_T 3) rfl (by decide+kernel)
def s24_x_4:=toC256 s24_d_4
abbrev s24L5:=LevelN true s24_T 5
theorem s24g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 4 19 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s24_PM s24_QM s24_C16 s24_x_4 Wp hs=true):s24L5 Wp:=levelStep_fast (nx:=s24_x_4) hs s24_cfg s24_l_4 rfl h
def s24d5_0:=s24s 40 [0x3439d91c9e85197b90a727a12242a65095ed068facf44dff064d5a7a2763263d849ff9890544bda0407b8fe5424fb3e8f7e7e57b2c9ecba8bca2024091484bd15347dbf13124a4fc82d28d0abd7da3aebd97356b2b907d]
set_option maxHeartbeats 0 in
theorem s24l5_0:s24L5 s24d5_0:=s24g5 (s24h 87 22 [0x7cb9de1ccce7d3388781230a7c62c0fc4c7b017d31ec9cf8d719de1f1ba73813103e3d328111a6bc71d78bc706]) (by decide+kernel)
def s24d5_1:=s24s 6 [0x13e051cfc424765101164f866af]
set_option maxHeartbeats 0 in
theorem s24l5_1:s24L5 s24d5_1:=s24g5 (s24h 12 32 [0x8f8e388e7df]) (by decide+kernel)
def s24_d_5:=(s24d5_0++s24d5_1)
theorem s24_l_5:s24L5 s24_d_5:=(LA s24l5_0 s24l5_1)
def s24_x_5:=toC256 s24_d_5
def s24_d_6:=s24s 15 [0x140081601221d084061f8a987bfe0c4250fc0adcfc83d]
set_option maxHeartbeats 0 in
theorem s24_l_6:LevelN true s24_T 6 s24_d_6:=levelStep_fast (nx:=s24_x_5) (s24h 201 22 [0x19bc3d5052c06620a028e5d685b439e60dc7350c419aaaa15d6142a2acf31cf1751019a1b7a26d6cc850be316d3d0c95d0451456afa8535220e68d3c23612a5253617f084684dfc476c3cc860ebac621103e156782f2cf1bb9e12f8d522fc44361bb08586c31]) s24_cfg s24_l_5 rfl (by decide+kernel)
def s24_x_6:=toC256 s24_d_6
def s24_d_7:=s24s 1 [0xff]
theorem s24_l_7:LevelN true s24_T 7 s24_d_7:=levelStep_fast (nx:=s24_x_6) (s24h 12 22 [0x5dddddd854f2]) s24_cfg s24_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L:LowN true s24_R s24_T 8:=lowSearch s24_B s24_l_7 (by decide+kernel)

def s25_T:Nat:=0x2ca02ca02ca02ca
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s25_B s9_B s9_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s25_B s9_B s9_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,64,0x80,0x200]
def s25_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 2 [0x781e41d]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 5 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
def s25_x_3:=toC256 s25_d_3
def s25_d_4:=s25s 1 [0x7f]
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nx:=s25_x_3) (s25h 3 5 [22]) s25_cfg s25_l_3 rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 5:=lowSearch s25_B s25_l_4 (by decide+kernel)

def s26_T:Nat:=0xaca0aca0aca0aca
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s26_B s5_B s5_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s26_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [0x7f]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide+kernel)

def s27_T:Nat:=0xaaecaaecaaecaaec
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s27_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x7f]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 3 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 4:=lowSearch s27_B s27_l_3 (by decide+kernel)

def s28_T:Nat:=0xacecacecacecacec
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s28_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x7f]
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 4:=lowSearch s28_B s28_l_3 (by decide+kernel)

def s29_T:Nat:=0x88aad8f888aad8f8
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,1,17)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x3333333333333333,5,[2,0,4,3],false):=mkSlice (w:=0) s29_B s25_B s25_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xff000000ff00,3,[1,2,0],false):=mkSlice (w:=8) s29_B s9_B s9_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0x33003300330033,3,[0,2,4],false):=mkSlice (w:=0) s29_B s9_B s9_L (by decide+kernel)
theorem s29_s_3:SliceProp true s29_R s29_T (0xf000f000f000f000,3,[4,0,1],true):=mkSlice (w:=12) s29_B s5_B s5_L (by decide+kernel)
theorem s29_s_4:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true):=mkSlice (w:=4) s29_B s26_B s26_L (by decide+kernel)
theorem s29_s_5:SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,2,1,4],false):=mkSlice (w:=0) s29_B s27_B s27_L (by decide+kernel)
theorem s29_s_6:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[1,0,2,4],false):=mkSlice (w:=8) s29_B s12_B s12_L (by decide+kernel)
theorem s29_s_7:SliceProp true s29_R s29_T (0xffff0000ffff,4,[1,2,0,3],false):=mkSlice (w:=0) s29_B s28_B s28_L (by decide+kernel)
theorem s29_s_8:SliceProp true s29_R s29_T (0x3030303030303030,3,[3,4,0],true):=mkSlice (w:=4) s29_B s9_B s9_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x3333333333333333,5,[2,0,4,3],false),(0xff000000ff00,3,[1,2,0],false),(0x33003300330033,3,[0,2,4],false),(0xf000f000f000f000,3,[4,0,1],true),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0xff00ff00ff00ff,4,[0,2,1,4],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0xffff0000ffff,4,[1,2,0,3],false),(0x3030303030303030,3,[3,4,0],true)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
 · exact s29_s_3
 · exact s29_s_4
 · exact s29_s_5
 · exact s29_s_6
 · exact s29_s_7
 · exact s29_s_8
def s29_C:=uC [0x206188008110000e01802804006008008000b]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[3,4,5,6,7,11,12,14,15,17,19,21,23,27,31],[0,1,2,8,9,10,13,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def s29_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 11 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (12,4)) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [0x222a7]
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nx:=[]) (s29h 0 14 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl (by decide+kernel)
def s29_x_3:=toC256 s29_d_3
def s29_d_4:=s29s 13 [0x244421d118a5cd34761228e8729c754ec50c3e1228e967910724bb92e67b6b]
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nx:=s29_x_3) (s29h 3 14 [0xa7]) s29_cfg s29_l_3 rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
def s29_d_5:=s29s 10 [0x7dc244fdd1b8804627f900e2f0eb110fd73b]
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nx:=s29_x_4) (s29h 37 14 [0x2e3af7eede0d4962ed2934d5d0d6a1042db]) s29_cfg s29_l_4 rfl (by decide+kernel)
def s29_x_5:=toC256 s29_d_5
def s29_d_6:=s29s 1 [0xff]
theorem s29_l_6:LevelN true s29_T 6 s29_d_6:=levelStep_fast (nx:=s29_x_5) (s29h 19 14 [0x598c87821c73]) s29_cfg s29_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 7:=lowSearch s29_B s29_l_6 (by decide+kernel)

def s30_T:Nat:=0xae2aa000ae2aa
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,10,14),(3,3,11),(4,5,21)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s30_B s25_B s25_L (by decide+kernel)
theorem s30_s_1:SliceProp true s30_R s30_T (0xff000000ff00,3,[2,0,1],false):=mkSlice (w:=8) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_2:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[4,3,1,2],true):=mkSlice (w:=1) s30_B s17_B s17_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xcccccccccccccccc,5,[0,2,3,4],false),(0xff000000ff00,3,[2,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,1,2],true)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s30_s_0
 · exact s30_s_1
 · exact s30_s_2
def s30_C:=uC [0x1862000080080004]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[1,3,5,7,9,13,14,15,17,19],[0,2,4,6,8,10,11,12,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,32,0x80,0x200,0x2000,0x4000,0x8000,0x20000,0x80000]
def s30_QM:List Nat:=[1,4,16,64,0x100,0x400,0x800,0x1000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 4 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65539,3)) else (bif bt v 2 then (1,3) else (0,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 7 [0x62ad12095924e4e0846c90e5586f978bebb]
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nx:=[]) (s30h 0 7 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl (by decide+kernel)
def s30_x_4:=toC256 s30_d_4
def s30_d_5:=s30s 10 [0x48874060f87e70123b1007020223f]
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nx:=s30_x_4) (s30h 14 7 [0x17c39f6464f944]) s30_cfg s30_l_4 rfl (by decide+kernel)
def s30_x_5:=toC256 s30_d_5
def s30_d_6:=s30s 1 [0xff]
theorem s30_l_6:LevelN true s30_T 6 s30_d_6:=levelStep_fast (nx:=s30_x_5) (s30h 13 7 [0x2a5466d4]) s30_cfg s30_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 7:=lowSearch s30_B s30_l_6 (by decide+kernel)

def s31_T:Nat:=0xac00ac00ac00ac0
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s31_B s3_B s3_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[64,0x80,0x200,0x800]
def s31_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [0x7f]
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl (by decide+kernel)
theorem s31_L:LowN true s31_R s31_T 5:=lowSearch s31_B s31_l_4 (by decide+kernel)

def s32_T:Nat:=0x98b898b898b898b8
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s32_B s7_B s7_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[8,16,32,0x80,0x800,0x1000,0x8000]
def s32_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def s32_C16:=toC16 s32_t.cuts
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [0x7f]
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl (by decide+kernel)
theorem s32_L:LowN true s32_R s32_T 5:=lowSearch s32_B s32_l_4 (by decide+kernel)

def s33_T:Nat:=0x98b8d8f098b8d8f0
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s33_B s7_B s7_L (by decide+kernel)
theorem s33_s_1:SliceProp true s33_R s33_T (0xaaaa0000aaaa,3,[1,2,3],false):=mkSlice (w:=1) s33_B s9_B s9_L (by decide+kernel)
theorem s33_s_2:SliceProp true s33_R s33_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s33_B s9_B s9_L (by decide+kernel)
theorem s33_s_3:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true):=mkSlice (w:=4) s33_B s31_B s31_L (by decide+kernel)
theorem s33_s_4:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,5,[1,0,2,4],false):=mkSlice (w:=8) s33_B s32_B s32_L (by decide+kernel)
theorem s33_s_5:SliceProp true s33_R s33_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s33_B s32_B s32_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xff000000ff000000,4,[0,1,2],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s33_s_0
 · exact s33_s_1
 · exact s33_s_2
 · exact s33_s_3
 · exact s33_s_4
 · exact s33_s_5
def s33_C:=uC [0x28040060080080006]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[4,5,6,7,11,12,14,15,19,20,21,23,27,28,31],[0,1,2,3,8,9,10,13,16,17,18,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x80000000]
def s33_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x2000,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def s33_C16:=toC16 s33_t.cuts
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 6 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (65538,4)) else (65537,3)) else (2,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s33s:=Packed.states g_in5 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_5:=s33s 3 [0x4c3e38bdb3f]
theorem s33_l_5:LevelN true s33_T 5 s33_d_5:=levelStep_fast (nx:=[]) (s33h 4 9 [0x173e]) s33_cfg (LevelN_nil true s33_T 4) rfl (by decide+kernel)
def s33_x_5:=toC256 s33_d_5
def s33_d_6:=s33s 1 [0xff]
theorem s33_l_6:LevelN true s33_T 6 s33_d_6:=levelStep_fast (nx:=s33_x_5) (s33h 12 9 [0x3167243]) s33_cfg s33_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L:LowN true s33_R s33_T 7:=lowSearch s33_B s33_l_6 (by decide+kernel)

def s34_T:Nat:=0x88b8f0f088b8f0f0
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,18,19),(1,17,19),(2,0,4),(3,20,28),(4,3,19)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s34_B s12_B s12_L (by decide+kernel)
theorem s34_s_1:SliceProp true s34_R s34_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s34_B s9_B s9_L (by decide+kernel)
theorem s34_s_2:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true):=mkSlice (w:=4) s34_B s23_B s23_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xffff0000ffff0000,4,[0,1,2,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s34_s_0
 · exact s34_s_1
 · exact s34_s_2
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[4,5,6,7,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s34_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s34_C16:=toC16 s34_t.cuts
set_option maxHeartbeats 0 in
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 3 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65540,2)) else (0,1))
def s34s:=Packed.states g_in5 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_5:=s34s 1 [0xff]
theorem s34_l_5:LevelN true s34_T 5 s34_d_5:=levelStep_fast (nx:=[]) (s34h 4 6 [0x9a]) s34_cfg (LevelN_nil true s34_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L:LowN true s34_R s34_T 6:=lowSearch s34_B s34_l_5 (by decide+kernel)

def s35_T:Nat:=0x88ba88ba88ba88ba
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
def s35_Z:List SliceD:=[]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=fun _ h=>by cases h
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide+kernel)
def s35_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s35_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s35_C16:=toC16 s35_t.cuts
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [0x7f]
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nx:=[]) (s35h 0 3 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl (by decide+kernel)
theorem s35_L:LowN true s35_R s35_T 4:=lowSearch s35_B s35_l_3 (by decide+kernel)

def s36_T:Nat:=0x8888bab88888bab8
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xf000f000f000f000,3,[4,1,0],true):=mkSlice (w:=12) s36_B s5_B s5_L (by decide+kernel)
theorem s36_s_1:SliceProp true s36_R s36_T (0xffff0000ffff,4,[0,2,3,1],false):=mkSlice (w:=0) s36_B s27_B s27_L (by decide+kernel)
theorem s36_s_2:SliceProp true s36_R s36_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s36_B s12_B s12_L (by decide+kernel)
theorem s36_s_3:SliceProp true s36_R s36_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s36_B s35_B s35_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xf000f000f000f000,3,[4,1,0],true),(0xffff0000ffff,4,[0,2,3,1],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s36_s_0
 · exact s36_s_1
 · exact s36_s_2
 · exact s36_s_3
def s36_C:=uC [0x60080080004]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[3,4,5,7,9,11,12,13,15,19,23,27,31],[0,1,2,6,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s36_QM:List Nat:=[1,2,4,64,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s36_C16:=toC16 s36_t.cuts
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 4 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s36_PM s36_QM s36_C16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65537,2) else (1,2)) else (0,1))
def s36s:=Packed.states g_in5 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_4:=s36s 2 [0x1287ff37]
theorem s36_l_4:LevelN true s36_T 4 s36_d_4:=levelStep_fast (nx:=[]) (s36h 0 7 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl (by decide+kernel)
def s36_x_4:=toC256 s36_d_4
def s36_d_5:=s36s 1 [0xff]
theorem s36_l_5:LevelN true s36_T 5 s36_d_5:=levelStep_fast (nx:=s36_x_4) (s36h 8 7 [0x5d9]) s36_cfg s36_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L:LowN true s36_R s36_T 6:=lowSearch s36_B s36_l_5 (by decide+kernel)

def s37_T:Nat:=0x80808f8080808f80
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s37_B s12_B s12_L (by decide+kernel)
def s37_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s37_s_0
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[7,8,9,10,11,15,23,31],[0,1,2,3,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[0x80,0x100,0x200,0x400,0x800,0x8000,0x800000,0x80000000]
def s37_QM:List Nat:=[1,2,4,8,16,32,64,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s37_C16:=toC16 s37_t.cuts
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 1 0xffffff 0x1000000 (ofL [0x1000001000001,0x1000001000,0x1000001000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s37_PM s37_QM s37_C16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s37s:=Packed.states g_in5 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_4:=s37s 1 [0xff]
theorem s37_l_4:LevelN true s37_T 4 s37_d_4:=levelStep_fast (nx:=[]) (s37h 0 4 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L:LowN true s37_R s37_T 5:=lowSearch s37_B s37_l_4 (by decide+kernel)

def s38_T:Nat:=0x8898889888988898
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s38_B s7_B s7_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[8,16,0x80,0x800,0x8000]
def s38_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s38_C16:=toC16 s38_t.cuts
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s38_PM s38_QM s38_C16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_4:=s38s 1 [0x7f]
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nx:=[]) (s38h 0 4 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl (by decide+kernel)
theorem s38_L:LowN true s38_R s38_T 5:=lowSearch s38_B s38_l_4 (by decide+kernel)

def s39_T:Nat:=0xac00ac00ac00ac
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
def s39_Z:List SliceD:=[]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=fun _ h=>by cases h
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide)) (by decide+kernel)
def s39_PM:List Nat:=[4,8,32,0x80]
def s39_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s39_C16:=toC16 s39_t.cuts
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s39_PM s39_QM s39_C16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_3:=s39s 1 [0x7f]
theorem s39_l_3:LevelN true s39_T 3 s39_d_3:=levelStep_fast (nx:=[]) (s39h 0 3 [0]) s39_cfg (LevelN_nil true s39_T 2) rfl (by decide+kernel)
theorem s39_L:LowN true s39_R s39_T 4:=lowSearch s39_B s39_l_3 (by decide+kernel)

def stop_T:Nat:=0xff00222a0e0a222a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,17,49)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x808080800000000,3,[3,4],true):=mkSlice (w:=35) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xff00ff00,5,[0,4,1,2],false):=mkSlice (w:=8) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,5,3],true):=mkSlice (w:=17) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[3,4,0,1],false):=mkSlice (w:=32) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0xf000f00,3,[4,0,1],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[3,5,0,1,2],false):=mkSlice (w:=16) stop_B s36_B s36_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[3,4,0],false):=mkSlice (w:=34) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,4,3],true):=mkSlice (w:=33) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0x3000300030003000,3,[5,0,4],false):=mkSlice (w:=12) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0x3333000033330000,4,[3,5,0,2],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0x808080808080808,4,[5,3,4],true):=mkSlice (w:=3) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[3,0,1,5],false):=mkSlice (w:=16) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0x8888888888888888,6,[2,5,3,4],true):=mkSlice (w:=3) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xcccccccc00000000,5,[3,4,0,2],false):=mkSlice (w:=34) stop_B s38_B s38_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0x3030303000000000,3,[3,0,4],false):=mkSlice (w:=36) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x8888888800000000,4,[2,3,4],true):=mkSlice (w:=35) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0xaa00aa00,3,[2,1,4],true):=mkSlice (w:=9) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,4,3],true):=mkSlice (w:=33) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xc0c0c0c,3,[4,0,3],false):=mkSlice (w:=2) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xf000f000f000f000,4,[5,4,0,1],false):=mkSlice (w:=12) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[3,4,0,1],false):=mkSlice (w:=36) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[3,5,0,2],false):=mkSlice (w:=18) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0x3333333333333333,6,[3,5,0,2,4],false):=mkSlice (w:=0) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[4,5,0,2,1],false):=mkSlice (w:=8) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[1,4,5],true):=mkSlice (w:=13) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xffffffff,7,[0,3,4,1,2],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0x8888000088880000,3,[2,5,3],true):=mkSlice (w:=19) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,5,0,4],false):=mkSlice (w:=4) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,4,3],true):=mkSlice (w:=37) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[3,4,0,1,5],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xcccccccc,4,[4,0,3,2],false):=mkSlice (w:=2) stop_B s39_B s39_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,5,[3,5,4,0,1],false):=mkSlice (w:=4) stop_B s37_B s37_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,4,3,5],true):=mkSlice (w:=5) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0x3300330033003300,4,[5,0,4,2],false):=mkSlice (w:=8) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3],true):=mkSlice (w:=1) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0x303030300000000,3,[3,0,4],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0x3c3c3c3c3c3c3c3c,9,[3,4,0,1,5],false):=mkSliceEq (w:=0) (vi:=1) (vj:=2) (ng:=true) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0xcccccccc33333333,9,[3,4,1,0,2],false):=mkSliceEq (w:=0) (vi:=1) (vj:=5) (ng:=false) stop_B s13_B s13_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x808080800000000,3,[3,4],true),(0xff00ff00,5,[0,4,1,2],false),(0x2222000022220000,3,[2,5,3],true),(0xf0f0f0f00000000,5,[3,4,0,1],false),(0xf000f00,3,[4,0,1],false),(0xffff0000ffff0000,6,[3,5,0,1,2],false),(0x303000003030000,3,[3,0,5],false),(0xc0c0c0c00000000,4,[3,4,0],false),(0xa0a0a0a00000000,4,[1,4,3],true),(0x3000300030003000,3,[5,0,4],false),(0x3333000033330000,4,[3,5,0,2],false),(0x808080808080808,4,[5,3,4],true),(0xf0f00000f0f0000,4,[3,0,1,5],false),(0x8888888888888888,6,[2,5,3,4],true),(0xcccccccc00000000,5,[3,4,0,2],false),(0x3030303000000000,3,[3,0,4],false),(0x8888888800000000,4,[2,3,4],true),(0xaa00aa00,3,[2,1,4],true),(0xaaaaaaaa00000000,5,[1,2,4,3],true),(0xc0c0c0c,3,[4,0,3],false),(0xf000f000f000f000,4,[5,4,0,1],false),(0xf0f0f0f000000000,4,[3,4,0,1],false),(0xcccc0000cccc0000,4,[3,5,0,2],false),(0x3333333333333333,6,[3,5,0,2,4],false),(0xff00ff00ff00ff00,7,[4,5,0,2,1],false),(0xa000a000a000a000,3,[1,4,5],true),(0xffffffff,7,[0,3,4,1,2],false),(0x8888000088880000,3,[2,5,3],true),(0x3030303030303030,4,[3,5,0,4],false),(0xa0a0a0a000000000,3,[1,4,3],true),(0xf0f0f0f0f0f0f0f,7,[3,4,0,1,5],false),(0xcccccccc,4,[4,0,3,2],false),(0xf0f0f0f0f0f0f0f0,5,[3,5,4,0,1],false),(0xa0a0a0a0a0a0a0a0,4,[1,4,3,5],true),(0x3300330033003300,4,[5,0,4,2],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3],true),(0x303030300000000,3,[3,0,4],false),(0x3c3c3c3c3c3c3c3c,9,[3,4,0,1,5],false),(0xcccccccc33333333,9,[3,4,1,0,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:=uC [0x62c8d10111a20724620e48c8248d10592318a2460908288d0c111810023441446040c8c083905102234204404814828c412320824620046062c868c310120423c100478110210822300800f81e03a0700d81a18821a3084340c81802e0580a8140260480881001e0380680c0160280480800e01802804006008008003e,0x10024c31648c8249188112310724c42a2008606582090c0810c422318724a12a41688c81c6211188b903a2309710043440a48c410930c011a20720844612a31088c65c4010d0838c422318024a300478830918c510422318418841a41448c610929040c422310524608c8048c10311a2022303084686008c0c411a24,0x4a12e31088c6502090c10504121801420544620c498050411131020c022519710444c32e41688c45c8391184012520e24640849405c6211182611420544630831686845c83111882083a2620520844641431488c8188090d00b8c221a1820824303064944088211184012609510343002e41088c65c811128088c220d20,0x8b90222510210744612e30089440041d130cb841a2508324c41641888c6002090c00b88222611708044c3061008946548111288b8c022509620143020441488c65c209128400c022510610744c62a31040ec8c05c41d118cb88022620418744a3084088942089304a90622321510444c02a308868408629118c20c021a1d,0x6502051284008322609718344a4044982089290a88122310524c41246005c82911881103a2319720044a32820a88c408831118c190222519710744c206498450205130cb84022521718744a02a2088986508251184b88022611708344c42e20488c20493040083a2621610444c404414860410401130cb8812231e,0x4190322520e20444a12e4048988389280b883a253051881026463004986008191284008222518324c50451c408c9405c8111284b881a2619408044c60051a408c946109308204022620624a12e4068948542091308a04022509720044a20441c88c2544091188b84022520624c100404898408815118cc1451023251d,0x41420d1308284022620024a20849420c9284b90722518810744a1002068948102011288390122610724a42e20e894608928400c222610420244c10020089462c9310204b80732520324a614100310c94a6c4102259318510204732508008a18864a12e2068948049304010322501710744c20830889841062d13040083a251e,0xb90322601420544c41641c88c40c9284b8c1a2601520444a504514408c948542011308288222618824a40831089460080d129000c022530e28010464c30010689465c20d1308012519710744a32e1008982006211284b8c022620410044a1284028988149310392511520444a10620c898c1465c4099188a8402261d,0x60c32e204c8cc18620409918c58c1a2630519010264641c400894854401130400c3a2618420644a614408118c9461c9308b8c222520108044c42c10089845c20d1290b84122508018744a200106894850205129070c022510418844c20e3008982049284b88022530a28620e64a300106898200601130400c1a261b,0x18704008732608000e10e64c43451c208c9827c8008380321290a8c3a2519510244602e40e89405c61d130c390322520408344a32820889446ca3841193100904a1818824c12a3168988106091298b90288132310418044c32e40e8946008290c1c518014690242519720344a61c208010c98c38810239929851020c432519,0x18b08344c23051c208c98608209128400c422618018844a61c208114c9826c800839928c008022520e08244a40030e894838201128400c122529b08308964c70061a408119094c3481023192902046007b2520018444a10030889426c80c03192882040044b2609b20000c64a30430889420062d1318888200432618,0x10010700632508020e00c64a61051c408c9420c411130519c718014690252538e30028d20484a53a61c20801109841c8391314114708232610720c44c200308894600611129851488823260d]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,3,5,9,13,17,19,25,26,27,33,35,37,41,45,56,57,58,59,60,61,62,63],[0,2,4,6,7,8,10,11,12,14,15,16,18,20,21,22,23,24,28,29,30,31,32,34,36,38,39,40,42,43,44,46,47,48,49,50,51,52,53,54,55])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x200,0x2000,0x20000,0x80000,0x2000000,0x4000000,0x8000000,0x200000000,0x800000000,0x2000000000,0x20000000000,0x200000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (88,11) else (73,11)) else (bif bt v 10 then (70,11) else (69,11))) else (bif bt v 9 then (bif bt v 10 then (68,11) else (67,11)) else (bif bt v 10 then (65,11) else (64,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (61,11) else (58,11)) else (84,10)) else (bif bt v 9 then (76,10) else (63,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (60,10) else (56,10)) else (bif bt v 9 then (55,10) else (54,10))) else (bif bt v 8 then (bif bt v 9 then (53,10) else (50,10)) else (bif bt v 9 then (47,10) else (46,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (21,10) else (11,10)) else (52,9)) else (bif bt v 8 then (51,9) else (49,9))) else (bif bt v 7 then (bif bt v 8 then (48,9) else (45,9)) else (bif bt v 8 then (44,9) else (43,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (42,9) else (35,9)) else (bif bt v 8 then (34,9) else (32,9))) else (bif bt v 7 then (bif bt v 8 then (17,9) else (10,9)) else (41,8))) else (bif bt v 6 then (bif bt v 7 then (40,8) else (39,8)) else (bif bt v 7 then (38,8) else (36,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (31,8) else (29,8)) else (bif bt v 7 then (28,8) else (27,8))) else (bif bt v 6 then (bif bt v 7 then (26,8) else (22,8)) else (bif bt v 7 then (16,8) else (13,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (6,8) else (5,8)) else (65540,7)) else (bif bt v 6 then (65538,7) else (37,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (33,7) else (30,7)) else (bif bt v 6 then (25,7) else (24,7))) else (bif bt v 5 then (bif bt v 6 then (23,7) else (20,7)) else (bif bt v 6 then (18,7) else (15,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (12,7) else (4,7)) else (65544,6)) else (bif bt v 5 then (65539,6) else (9,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (8,6) else (7,6)) else (65543,5)) else (bif bt v 4 then (65542,5) else (65541,5))) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 4 [0x2405ebc3f009a517610c816b787d0104c945cfc1]
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nx:=[]) (stoph 0 369 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nx:=stop_x_3) hs stop_cfg stop_l_3 rfl h
def stopd4_0:=stops 40 [0xc8fc4140426685ad384320134510b41150bd4690057b38f855815a47a4e43e542c909a8a3f048bf8451a09a35134c28cb06aa2992cbca2d0a954a285b58a4c2a3382994a2494e30e88e85a8071591f11857a534068d4cf8467a6c18549300b051f2226160e046147c890462c03130447658f90da2da251c771a2800412b39385,0x34d428010ec85ea720a8b938c834e103c710c804]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 7 369 [0xa4512ccb4dd]) (by decide+kernel)
def stopd4_1:=stops 24 [0x3570c93093e20c02c5488dbc6684e81410fa0ad2ac35a4da2b051a0966e3e11400649644d4e1091fb14741243c860c2051b6237c1bc52308b48041767e031a578c4669a458a512de305a068f511c834e103c710c804c82f53c1]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 8 372 [0x8dd02915d02cb9]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 40 [0x4ba3de0a745bc57c41f0d400b4ac3e2f30a1f8098347660b72431487a60d9806e45e45279a88613798978bb1a7148f513d069d22113d069c122f9814de5fcbb26597d4f65ec3f197508f49945551f1a70fc9049f26546e32e69c104a8aa9f11cf54b0a3e1ad45006ccc2563074730f9a8c6600afd71f06c4bc93c3e4b51f14bd,3]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 1 369 [11]) (by decide+kernel)
def stopd5_1:=stops 40 [0x8286651dddcae32083c3e0b8ed96147c35bc33640f86630533519b1db437199671043080c0a7228045141f303b620f86a094854aa1a6d5004e8a1a6955bc41e22152e0ed802c7e0a820d771c1c8a11b0218e850181c15ec086104f028afb4cb06b9863a1411ec90109c8a42af10f9eb8a4f66243f243e08fcc383f16f3020fb5,0x305ba948a4f662c775275087aa4ac5236071aa]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 0 369 [0]) (by decide+kernel)
def stopd5_2:=stops 40 [0xe9c9c35a743f7844d26168fcca87e4068f900945a57013268ec9a4527b3221f9ac89ba3d1c79cbacc78ee38e3568ea6159806e45106189ba099cbc84600123507c72516110f985a5b08308a6c30c8a2cad899891a83eb331a0fc104a8d59f32b4d8d4a7921740d359f72759098e0a13438066a90d397284adc4c70410688fcd,1]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 5 369 [0x12816639]) (by decide+kernel)
def stopd5_3:=stops 40 [0x86385e067a51b0471601a4cf028059390c0276096b2c8d16b9b449790447618f92c6a53c946021c955328c050051f2c8440061a808800f6d0ec230040507ce666c7b804ce8f211a735b205332b3ccb87730398a8d390c886a2f004dd218914231515390ca968e1410fc3491473821db8fcd]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 14 370 [0x512a228144b2254c0b31ab9]) (by decide+kernel)
def stopd5_4:=stops 40 [0x110022ba7733a1efd2a636a5a4ed4ad40115595ee4f217ea0048ec561142ba29c841aa087c3661aa11e4c4066661e4ee046147c7210914d0eea3862038998794d9414e3218a0186cc145537c9bf4d618dc67045dc2ea3862038998794d8014e32601329d861b04a1c6433540028d80ed0500f9b]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 15 375 [0x32a140a25964512a72e50144a9a]) (by decide+kernel)
def stopd5_5:=stops 40 [0x291810d62701a18bb4fa573d360c2a4b805828fc151ad50e45d011c0ec0365c374323986878c2991a096283f2298a0c270058658fc0e602bd845b2cc2e08b05a39e9a573c1a6c4750d920ad3a1857b299a6a340099064e4334b5da23531e680d1ef9f13a2c8d4a79e07ba93cd74523d0e5dc8ea6159c614c73342a0133ea8fab,0x1986e4924f8270af2c30c7c8700d4]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 14 380 [0x64532a42a958a181658944a9cb]) (by decide+kernel)
def stopd5_6:=stops 40 [0x658a89535a8cc758340a33834d3948264e0fc9219ef143a2bee0e28e042072dc2703521b30dc823e27302928005b8dc9339afb868dcb43e616170292112e1a372d1c584d34524108709c1bd86e502be5b8a4a3dcc0851f074234fa0b39834f4a30a3e5b34e1f9e52f46740c971d29a559e68c3b8afb2714396c5b99a71b9a4e7,0x206420fc8]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 3 369 [0x1d0]) (by decide+kernel)
def stopd5_7:=stops 40 [0xd18a0cf24f0f81e019c963270c50c145e2c68496b133b21634d6094cd19cf855a8a45f087c73a13716121b47ac05b9f0ab521b45f0893e0e440548589f4a809a94182dd4c4521e80d0c2e8ba63ba1c1c585c35f08e18044b86e864730b0f1843869638a60e9b08c107e453ca429022c15034c42a3a03ca9c7149ad01a64213a3,0x9ad1236926bc6140451]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 6 382 [0x2815d09]) (by decide+kernel)
def stopd5_8:=stops 40 [0x449c921f2a6a87a1f7c04acf89a6aa69c61dad00a328f5e9cc16ef5a30e8f42a4da90f8a16d3e7335a1eda95b8946027db8f8aa43e5851f06a09f4e3e4a8018762b30acc87c529cee5719c71a4401b2be3e131874bd125374474f4c26f78bb21d1487a619ade1bb572017a88e3eac3634cec09ad2f9ab0fc9ad6233b278e0fab,0x383268848208f]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 30 383 [0x3944a0582abb94528ea6851d62c8144a9a0289538d5d0144a9ab]) (by decide+kernel)
def stopd5_9:=stops 40 [0x61f259728535240023673f05f063c363041ee48fc06619ade0f353930c5ef31b14c1050057e7c1d40f189e4181059dc3e23802cb65a113d2cb17f43698725bc89ca45fd2b400470d3089b28bf96d1df6caf1a6d60488fb2b4687d90a0571a6cd9a4d896d9af44c1f1964a408c45aa4f89a011458741353b04918d8348c288fe9,0x1824e8]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 12 392 [0x18ee81a571d4f2059]) (by decide+kernel)
def stopd5_10:=stops 40 [0x25c0372d62293cd63134730e19c93a0212972bd9cbacde87b08d3824674679bb56a626e54b809b743da8cd660bfa9ca9b87cd43e1ab02428f8b48f4221ef06af61ab5e2b180248ca7c2b0f948f04485044e1b36a3eb558cf044b71f134037247a713c87c93b2426a28f8006e6511ea1e44d5a166093c0c3e4717280022429789,0x1e820540463c029728d0458f88e78d95]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 33 394 [0x2405b6059481a90340b2eba6532a15d42a2a894748a05902895d765d0e5d]) (by decide+kernel)
def stopd5_11:=stops 40 [0x52cf95ce08fa216862a822ac93589caf3a901a2082f4f8d230a92e0160a3e854c1c382c51852706b053b41b885b458648f0aca51a4e34c809bf147c2dd433a70f8d26153c614c5b38a7401e08b849c0728f135600372d6a291e4c2a736914a5a60d3840c665a6d22907a625463f0389ab0eca8cd1a28465274129ca9b00d669f,0xd6e2f84219d27a14e601a8]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 18 394 [0x643031f818fc17c190c0c7e960c7e9fc2fa74974]) (by decide+kernel)
def stopd5_12:=stops 40 [0xa1936909823e25bc6d3219c4d350a004c8fd8512d3c825d24db698c4d36904b24764bc501a0bd3e51b278c2358256990ce269a8500216b3ee16538e8e268f49098b5a78a078a4f219263821cd6d3213aa00417a7cca42e81a699e42a38005083d5380e27233a10f875add278460065aa7ac0a719d6d338a8bc01aba8fd5386ed,0x347468193]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 66 401 [0xecc95d0cbe25960522fb92412cb2fc97c4a49431494300c0a18953564504a659f724ab01292e558202cab8173c02fb9]) (by decide+kernel)
def stopd5_13:=stops 40 [0xe808fd93ce6a33c83c1767e0740a3ac4f20f95a3e8048ce34a79e1f09d8058b11948a9e236a38d9040b13ea3053968d615ec7c9c808c668183120d30a7ea40f188df872158c234082eda8d032b2cf198cd32304162c3c663000a11f80cd2a31a504d8da453ca259a609b5e2ab653928d68d60949669a8d0021d93ec364d1eeb,0x483c10fc]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 103 412 [0x6281658a059758aa3b43f2c0a246d0fa8ed75d6287c3e850e5a258eba8502c8913452c1291496ec97ca20964ba09b974a286d751f6825760bc502bb248e87d416a82d1963a07c3eeba05740d12ecb740a254d0aa59]) (by decide+kernel)
def stopd5_14:=stops 40 [0x829737866c324f856c0531680473187c0c327bccac41466d45a282386b5d82187c4ef1f18f147910a38a3f3ae1f910d64379d5b83327c36608850dc15c1bb3e9b3a61edae58ea379807a4593e0d91f858b1a02313dc58c8e1180193ce8a8b0673d1c608e0af08e0e16263c1a610f89de5c8fc5bc860c2051b5277c3c83cf0fa7,0x2551d54d564e49700a]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 14 418 [0x69f461bae834f9d975315dd9]) (by decide+kernel)
def stopd5_15:=stops 40 [0x7cf083f29b9536402587c23864984b48ef1644d3f18864b5fa55806a1147c5a6034d0dc00648a59f15aa48e7a75305baa3a3d013becb46bc521e9834e1471851f0b740209d3e138ee8f8badc10fc5493c9bba90f0f8bcee89db13b23b8d2927a3730a8a866004b561f099854340534231a8058c55a750f40021bd3e8d9cd7abd,0x161465531763aa9673416e63a8ee110f7705db0ec86008f8]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 18 369 [0x1d06a7035981abd1835581a9c0d4eb60d4606a316dd05d9]) (by decide+kernel)
def stopd5_16:=stops 40 [0x12c787c470160434f89c211b68b70019214e7c5611001766321e68f236ea021f1cb62844a7b3d23f9e70ee1a6a303c6c9e795179804c00b140f89c90d1a553d6934ea615a98bab91dd5719015210fc5486d1e9866a3ba115cee27b218297d0d868df72f5b043fdc93c68f641b5bc3e0b98bb1d54d69a11811a518eacdcf5]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 7 425 [0x8d9b94dd9]) (by decide+kernel)
def stopd5_17:=stops 40 [0x56a29ad12125e636c1850c51053e1a8db9ac89094147d1a1102351e506e112b2a29d28064e29b2f269c48562338c2c862ed8e5b86285fa0bf43c087c87053d690047350c086a49ef021e13f14864a32a55801e1616c60896868db8a64c80d0d076011c346dd3645111843f069854ec053168054fa1e323ac13766508dd008fa7,0xc2862de3e3300d8e86e636c185]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 7 429 [0x2900b2059]) (by decide+kernel)
def stopd5_18:=stops 40 [0xf14c66390bf6801238db9f8a458e33168047f63936f8cc5a027f58e67ed4596c3e78c28f8b553d8227e48150dc7954c15a0231ab012165a8fe29799f73bcfa8f6110c5d1f53d9f33bcf887bac8f610f93cf78772cd08ad6b4f6a672cd43dd04a29022701d806caab0b56c94f217e52682f0036e5052706461662418b78c6cfb3,0x46505fa954c91d85a17ed002475513]
set_option maxHeartbeats 0 in
theorem stopl5_18:stopL5 stopd5_18:=stopg5 (stoph 4 431 [0x12ba459]) (by decide+kernel)
def stopd5_19:=stops 37 [0x6ba1b2d0dc9c467580bf137087c5a59a9d45c422a7d040a86f51a71a710d42f543dca6a52aa307d718f84e00dc42c4f86a4de152a1b7c65034d87d263021a1527c138019d72921d32b5417293570c9705885b822a3c2d5378d5d4366aad466123c2e226aa90033acb487497aa0b2d3570c950f10b5001151e13e017f3fe28fad,0x7944dd42cd609b845]
set_option maxHeartbeats 0 in
theorem stopl5_19:stopL5 stopd5_19:=stopg5 (stoph 19 424 [0x3aeab569583618bf3f8361b8d4be4ba17ddd67f]) (by decide+kernel)
def stop_d_5:=((((stopd5_0++stopd5_1)++(stopd5_2++(stopd5_3++stopd5_4)))++((stopd5_5++stopd5_6)++(stopd5_7++(stopd5_8++stopd5_9))))++(((stopd5_10++stopd5_11)++(stopd5_12++(stopd5_13++stopd5_14)))++((stopd5_15++stopd5_16)++(stopd5_17++(stopd5_18++stopd5_19)))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 (LA stopl5_3 stopl5_4))) (LA (LA stopl5_5 stopl5_6) (LA stopl5_7 (LA stopl5_8 stopl5_9)))) (LA (LA (LA stopl5_10 stopl5_11) (LA stopl5_12 (LA stopl5_13 stopl5_14))) (LA (LA stopl5_15 stopl5_16) (LA stopl5_17 (LA stopl5_18 stopl5_19)))))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 40 [0xfa09b3d17cd081a23e36c62b76c532d66615552dc014ba5db68c28f8f401f3a3f041e68fbe947cc2d98077298531e4c127330f94bb004851f9c87ca7b14de782893c66b0411ea5b3076601b3e149ce68043f9836e01bd207149f4d366a379856e252299ea8f8047e252297d51f1fc11f6a5f088013d04891b4c1b7006e628fbd,0x1030e94]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 43 369 [0x755bb9d8d00cec6bb919d8d1d1d47daee8fb447da5f0297c0c12fca2f85f5185f467a]) (by decide+kernel)
def stopd6_1:=stops 40 [0x1ba8a4f68247f6d30497cdd5423ed461856e00533d30bb8a5f5e2bf593ba408c7d42fb705755fa07140a3fbc57eb1ee25e1fa9f4fbc626f12fb8afd018fe78fbd1bf630d1256b18bd44bdf103e38d461810366eda22fc00a67a6040d776d11fc52fbc11e2df59770fd2fa09ed10350fd]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 36 370 [0x41e0058c529d49c418797c2f87897c3fd817c3c2f8787fb]) (by decide+kernel)
def stopd6_2:=stops 40 [0xa6f3c18f1b5d66e61facf209f4a85120e96790411ecb6019d820b36d657e4f66893b4859ae6289a241f2863c84700356820c77348470039c824ce6900e7209f643f348067a0894d71f36aaba3e805c58fcd5b551d4039a8218ecb719d533401ce411276908f67900e6209f383a2a5c24a40ff1]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 56 371 [0x1eac3c3c4a67b40a94a15a15a53fa339a85b4de7635156a10d1093811d0a2ad04adc6382af18845ba38e2]) (by decide+kernel)
def stopd6_3:=stops 40 [0x704789bd22823000265e1167786fa24fadae1100157d0fcc1b75d198aba29008c00cf556d73790f34fa18eb9bcaaca85f682c7f2674fa019ea46020e966d01e98f8d4a3ed470c3598014e7261b98a6f359b987eb14293074b1e6a3860939987ca5d8014e726093730f95cfb]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 34 372 [0xeba92719d5d5a488b5116847498a32d9461b260b50a697cd0287ab25078ab0f]) (by decide+kernel)
def stopd6_4:=stops 40 [0x22567a2aa21ae8c0a7d041d240f8da60bf59bd098bf005fa28f9ed088fe09b6d2f804fc12b0adf41e3f9ea8a47a012050fd03c49bde6b38829cd4f54025b9614dd520cbbf063c66748b04700447274810430f8cf7023371992e6022603e1b826d96022d73c44430fbaee1f4517a63af10fcc337bc6ec037a422297da0d7f]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 35 377 [0xea05d750815d57563a01645baea034ea755e315c1db7]) (by decide+kernel)
def stopd6_5:=stops 40 [0x485470010d397e14a297d1a70fe11801232fe48fc23002af04f6a84fa08894294f97932814219704826547e32e08294f8bc22004fca20257e85d1b749f8215569edba14a82254197155450a93f0414ad3c895065c9050009550fc1052b671972dc2545551dc10748529f368d389f822014a213cd]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 62 378 [0x3f9a2c5828155ba7f3494d33e5aadd4e269a1534c0f2052282532a1630381436a5129b098c02a11b4d084a45275a6212d]) (by decide+kernel)
def stopd6_6:=stops 40 [0x1b8c7f505f41050883e5d088013f348089cd378447bb00869010fb1795003767e614220f8f22f2419dd0d93f30cde62bb00299ef22fc75d427d00dc283f047e220fc9a014fa43886ba3529f5b7d4f806760958d9ac033d041ea40f9b45c42956fa193fa2783fa8c30cde632f1bb0014a28fbd]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 32 393 [0x1da41c84a03c81d25fc30c52b94249244c]) (by decide+kernel)
def stopd6_7:=stops 40 [0x1452289c7f16f5082434fa019b19e9450b7826bb44a9f45bfb083e3d21527e619bcc57600533d14d5dc2d57b0e34fa018fa428d3f927eb17718947e00129f169509f4027e91012df4469fd109bbaef43e1fc514831ed461866f319795d8508a67a486011f8508a5f68747fe4142bf]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 43 398 [0x2066703318197c0cb61d1d748dd160caed62c195dac58b7406536b0c192d21e8193c0c8e90f0192c8191d20db]) (by decide+kernel)
def stopd6_8:=stops 40 [0x210d77b27b4a727d8c8f079d3fa3d1fd40f3afb4761fc030d33d28c04d77b0f3b3ddc213e9a4fca110a8257e8e47f10442bb93e802fd594a2df46e28d47f6e55de8ccfb2434894fa60b716f148f401eba7f4623f921ec4697016fe08fcf5d22df45e3f8b7871afb45a28ac7f3d704ef]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 53 407 [0x753aae033d819cc3a3a2508ee833d819cceba6c741d0ee82072eb972833b835833b819bc0cd6067303358e720cde066b4cb0]) (by decide+kernel)
def stopd6_9:=stops 40 [0x3459a0509d5435d9d423801cd763869c48eca51d55fc57f9410c755b8cc0c3f76750431d37d32e9e0420fd34c7c9f7e38f9754138e8afb831cd4fd4839c854b1a654f507673515f20dd42a51f4134ee6735a431d95b9d9d4924639941119baa9ecb3a8210f7552cf2020ff5]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 45 415 [0x160530db225531a4532cafebfb3a32a96ddd4edc53e5496a5fc35fd015d12bb2ecd140b2bfbabf814bb6c8b]) (by decide+kernel)
def stopd6_10:=stops 40 [0x21ff207cda013f04ad2b7d1f87f00cf4122207cda013f045a2b7a2883f9014d6a002a54dd43750b77c97130e6b78839c854b076c031e986ebc1ae93a906eadd29f6b106ea6f29f45359d7038276eaa11c00d3a0ad3815ed55fcb419219d500073516567534e6a51a4009d5559d9d40162021395]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 61 424 [0xeeec0a80c90c5757769c4051d52b1475cb256b052f58dd172c5325b6f0592d15d129142282c9058b4c483942d8a93]) (by decide+kernel)
def stopd6_11:=stops 40 [0x6a720a1d94b4d8ade0939c62867508c00cdca3015c6aee866584aedcc6055d415c7471816ea7f2c6e2f60861f91c06061b820e9187e651bf67a53e019d8264ad6ada66f31acc80a6b500152a7256ff142ba8c5b055d9b85b9067aad64fc41d9e8d8b0a6d4f8066e08825b3b75a77003fe40fbd]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 27 419 [0x257f585a93a2e83659206cb03639d06c73a3b2e862c5a41a]) (by decide+kernel)
def stopd6_12:=stops 40 [0x7256e59433a8460066e0833559e419bcc6b32029ad40054b1b85ab730e320dd55cd1dc014717e4419b90597718984cddbb49dc00269720a17ac22d347700cdd230106bb02e231b3ab893bcc72f3598c14e6a4b2c19b20a054b076c025b8c14dd466d3bf063c66708e0048e4fc8cdc10c20113a7]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 42 421 [0xb42c58974a8ace76ab5cd3e34e980d4f901b5c9c341b4c00dae45da0d9e4e1a24e1a0da606cf270d4e1b29bb49]) (by decide+kernel)
def stopd6_13:=stops 40 [0x4de68f61c769baa46a2bca378a775169baabba7700c9c85d87f6c6ef6069b6700cdd230a3025d540136721740d3448b2ee3babcc86e5eb202a51dd0466000b2b120d3081e31bc828d5cdf53bc804d5cded3ba050a7598e5e6b32c29cd42bc828152c1db0096e58537557520f7]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 65 438 [0x2282cca2c40b8c539a0ecb916a6b4d8a6b78b283e6c9722d4b69b14b6e966dee8b4a1f040a7b9960591d41ac281565682f4bc59]) (by decide+kernel)
def stopd6_14:=stops 40 [0xa431fc9357d25120bbb7b87f14d56e002d58ec21838c82bd00ae687fc827d800ce4b081f1b804e49f84f905a77e49fac57f4ee18a85264fc7a482b700afa8fc67cb78f4906ceafa9bd6105ce0882d1bc230033d57b616a906ea3569f70304ec83756f5509f4027e2765a69dc1520a3f56fc09dc955427d52704bf]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 28 445 [0x753a0b5351690db4938b0d1aed35da9e9e014902bb9]) (by decide+kernel)
def stopd6_15:=stops 40 [0x5c2ee08257e1f33b7c8fb1d397a84a8deaef4923fa82fa08254bfcfb3d2387700cf410c9ab68458e6d644e24e8f62521069021cd3da1f6a5f3212fa0872cf3c76897c3ccbe8460067a08736d083468891f56048337a4527efa710d50026f50c2b720295ec60a941b7900529408ba7e60b71db148f4b5d7d48f20f7]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 46 436 [0x1c2daedc576c1c1c36d2b07070383909256881621d1466a71256838181bfc92b445501c0cea951d41bfc0db6915a]) (by decide+kernel)
def stopd6_16:=stops 40 [0x44ad104ca4fc10e65e1aa432ed10fc10e69e1aa8d0df1550b9477043967920b445f08cf410e0e93e3684aa4087cbe9343f8460065f81827679c104aa83e6d088013f6f9469b3ecb6486a53e82b4d9c2bd77a0b3c84ee8013338066e08b3338066e9180a13670d74a4b5de71750412a30fe7]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 42 450 [0x3dd1ad2ac81cf732b4aa1fda4c5a2ad729d01644a09458ad336254d2028948b2454d3]) (by decide+kernel)
def stopd6_17:=stops 40 [0x3fd1eed020c21f1f68a2d5f491458327e266d021f1f28b0fed020c214f89e118015d8e48dac9e50975020d089cbd841b04cc30d80836099891b43e2d846001ccf496d07ad1dfa106c13368cba10adb430d82463941f3c93ba101a7e402835ad13ba27a0d38e413b852a1f8222555e39af5044a1aabf]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 35 462 [0x1ec8a6542a1b60552ac4aa43f7293028055236d21b6ac3607]) (by decide+kernel)
def stopd6_18:=stops 40 [0x1a09ba7d6fd2554ef4a68a4e9f939adede67db42674fa013f84438edf69dd24cef683569f4223dd804349ec230034676b168b121868f611801a33b25541c71234f61e65f423003467a6fe86b28f7d6810adb471d3eb40c363a12368a0fbcd288a4f1fcc2d161cdf68b0af7]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 56 466 [0x3bd81d7c1e0ee6f61e7b2b540eb6077703b981dbc0ede0c65cb0c1dac0ece4ccb7d83b1907ec4a050fd83af903ab903a983c0c1d6cec1d5c0ea6763b40eae0753129330d]) (by decide+kernel)
def stopd6_19:=stops 40 [0x2c1a9789982087d1e39c056fa5f0ff518619bcc65e576d0533d26917e00231fa88617798bd8a5f453d2b2efc902353f09f458bbd068b7b7f8a5d1fc8a504053f0ab5bc27503b5a27f4b63fce5f439da2162cdfd1f85fade92ad13e9acac4a3f3ff5be965295cf7694aafb]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 54 478 [0x480dca1e21f20572878299609a66fb03dca09a66fb1b690db52c18e88a1affe05fff2d34d237d87a]) (by decide+kernel)
def stopd6_20:=stops 40 [0xff5770fd5f4a2d2f8433e1061aaa9e4ee09448c043957b6fc80ccf84186aaa793bb080e92978066e91808736777b84186aaab93bb37a4402ace118019b821cd9c974bb93bb080d9bd21ad56708c00cf410e66d0830d555d2776101b3da4db4805835a126dd69851fb80b27899a85cd0439244faf]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 23 482 [0x1d158144b6e42b6ea6dc9b756e90bd]) (by decide+kernel)
def stopd6_21:=stops 40 [0x359f64d24f69f47ac523d2693481eb789fd348a671fc9a497529941f821cd3c7acc2d0fd61d678258566708cdc11feab38467a08707e9f1b42358f84fad728118f846a7e13e9dd435d08a7c11469f4020d6fa631fc4053f0ab5be727d38c4c1187c1120833e4f005fac6c243ba83cd043820c22707d60d541a1ad4ee6161aadf,5]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 25 449 [0x201e0c03cd81e6c03cb81e4cac1e4c0f2e07935b8482b074]) (by decide+kernel)
def stopd6_22:=stops 40 [0x4e0e9bc7b51f846000a36027581da09578e5914de88a410963c2fc002847d1e3873d1091151dc033d48c043a71f36804fd22025bd1d46f51fb828ef0571a78cca7b17b69e1ce09808c00c0e75045a863c9f471f178440081ce831e44e808831e60687e11ec0fb0438f93c6349e50e064b6bf]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 14 450 [0x15cfe0f46907a3260f46901e7d211d2b]) (by decide+kernel)
def stopd6_23:=stops 40 [0x14f6566cfc9811acbc27d409636748d42df44971cb7d3c87f01419790ba0698e4de013f4880878d6f7111fc1387adf4ee3fa3d8e5be9d47f1db97d54b0fe5bac900871f4fa731fdc3472df4e23fb859027095be9bc53683f8009170f22904c24508082502ac72af009fa44045b6ef]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 19 455 [0x15ba576ead3b7103d3a401e9d292b]) (by decide+kernel)
def stopd6_24:=stops 40 [0x6726046ac637e4c08d67a13ec58126dd526472378c6a8235e5c68df51c30e4f31cbcd56385396911b08652bc00470fa8c30d9e62eb1c29b690ca6f4951cdb463537991b077db393faeb1c26edb488cb7933b6d3836170b2f1ab6079b36847002872d78c3810438fcf]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 20 460 [0x40f7607b72b40f5e07b32b07b703d981ebc0f5e07ab27a564a]) (by decide+kernel)
def stopd6_25:=stops 40 [0x9155b8e161087c7ac08b8c6350fc5c4732f7154713089fb448a7b8c690b097d1111cdb50048e145f443473939f4d463710d1ccbcfa45f8048548c0ea87c6e029ed1fbdbd42fc864523d0031a820527e22239578040143f30cde62bb1c299e911a10ca3fac394dc63585c611978c6a446f00ce413ea2c1c10fb7]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 46 495 [0x32eb92a12815599aa0544556b2373d55cac6d4a5cb55722b589b242a8556252ad21558214eb]) (by decide+kernel)
def stopd6_26:=stops 40 [0x4ec8bb4138ea378460008b62f08c00cf4105be43e6d0880164d0fc230033d0420ecda019e82287c87db6a0c5408ff416f101409d2fc44e727d49b71b4ef4fe5f889855a6f009fc224037194ee356820e42261e68fa1180094d97d3e96f147658044a67cce0126d0e2e8ff40e63a24556e31a2c210fbd]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 14 496 [0x3a51d1b741f4c00fa66b9a84a459]) (by decide+kernel)
def stopd6_27:=stops 40 [0x82259742fd848e199b474c132e8e48667504d750072b1d41066d954112c790419d646cd50028441f3cbc38708dbb46b65dc235e70e951695129bcb85978d5e46db50e9bd27581e79176bf382723416fa24be45bea147f0d3c887214de20391578271f46f08c00146a02c813a7c5e11002caa3f1cfc8f7]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 17 501 [0x669aed9968143e07c4b29a101f41f]) (by decide+kernel)
def stopd6_28:=stops 40 [0x392c0468c347d860e36f2b368ec7bcd36b5994f6118015db40836b638f011c687b69edd4068a0f9e4f6c7d8650cf2019d946020a16b64e65009551a5974f7004f4284f9e565c7d8613d679041cad6d016023d82107538066ba41a9f446daed60cdd46d4423e96296e8218e9be9974f020c7d4d3420224fbd]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 27 504 [0x4d219e687a029144a654d26ed20c3d30e3408]) (by decide+kernel)
def stopd6_29:=stops 40 [0x8f59e8058fb991d83dd470c4073330f4bb0029ce4c406e661e5ef8066b641a9eeb065e7006d508a64f6a1d6423409a0059a360830c3f4b4072f7e996cf02807e964761904569ec1173b5b49f4f651808565ad9ffaf639301737271ec51791c980dcdc9c7d8614cf3b1868215b597297b08c01006ccfbb]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 65 510 [0x912995322a904c6a1a986d9b50b50df69a6699fec6cda9dc6bd81657b902915a46894cb181e9c60792c107a6efed0d1340e67f9]) (by decide+kernel)
def stopd6_30:=stops 40 [0x232f66202e661e1c11e2f759398460048cec5360222987b7cd8028d6f9276fe6b17b1894ec7a53d86db5b08cedf36fdb00099dd84f609433cbe6c033b28c0459ad866af61da8edd006361469edd0265b00ced23010c6d7713027b00799dfa80fb]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 106 516 [0x8227c1136089704498223c1116088713f843f821dc8220c65087b0ae821fc10f6410ee434ad0f53f8c949fc21cc10de4210d608670421820dc107e085704318217c10a69fda56842d90aa8a10ae0853041995c084f041f9257082f042790842383c0212c2ae1096084704219041f8210dec20fd854107608370419820ac10769,0x208e0784418216d181e4b0f0f03c227d3f844d]) (by decide+kernel)
def stopd6_31:=stops 40 [0x567a33b3ff5ecc95072573149e4c958392bcc30a679d8c3410acd6118006cd8ec3071b7972d459b4763de695ac230033b0835b6a942f968461a9ec3286f2b3a9ec0050b3b4935edd4e6f2e56c7296e6a56c4550cbad50a4fa2e25ee33045d9dd461880cccc3c5d808028fb9]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 59 552 [0x96250e5bb8de69bb4d73da92fab0aa1da6cacaada8154bb0d2e28144a454bca2948555d5c6291ac878b148d655c7700f4c523595777]) (by decide+kernel)
def stopd6_32:=stops 40 [0x1c0335b20d47314f623619ad995a7b14f6560cbcd50daa115c9ed43ac847000271b0af6b741850219b5975a2508bd805458fc6dcbc5ec106187e9680e9ecca585d2cec8b4335b3274f7e996cf020c7e96456a90a5a19093e9ec030d044b3b7eb0bf5ec91d017ec2476d61b219bc9ae97b1595410fbb]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 28 558 [0x781e867ff7224dea9d168051287e787c939e4b9]) (by decide+kernel)
def stopd6_33:=stops 40 [0x7eb0ab5eca756b09d40ed2ed506ba39787b00cec10c6d7717b32942e94003ccefd27b04bacf42547dcd4b47b72b47294e694a019da95a3f5a2aa7b4a534c046002ed6022928d9d9836e0150a3e7ae663f844005da83f0d908e39a8e1873314d7200238dd46180ca8ff3]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 42 562 [0x4233d21e4686a430c0a255294b90e5bc2de60512939f39e4683c7742]) (by decide+kernel)
def stopd6_34:=stops 40 [0x2a31f66619d8a67351eaedf3600233b8cbdd44309cf604677c13d80e8cec7c5046d3d8c18060d04676f17b14f4acb9b9997b08c00a921f3b4571ef92046a7613e8b173389418940460004ceea357b7eba0bd940ad7213da000c229410154bb]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 65 561 [0x103bed0c32584799df6866508ef3bed411d608e73bed112cca8396efb79bbed968510896efb4396efb4238c8237c11c608df678c743bed44b039618efb652]) (by decide+kernel)
def stopd6_35:=stops 40 [0x4b3ab3c3371a5f7350a1477044e6d3c99cbe820cd6c56485e5a23d826ba7e6184f4f8f351860db800e5147cf6a447f08480a2fc05a66e15e9213ba000c6e15e19ab975a250aee288395427d1c728347350ee0924d53c033d28c0419ae842afa1cb393a8b8a7b60c17308ced82088a7b8cc11700a8fbb]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 27 571 [0xa2d40e57b4779a6b0581405cdfaa10d12cf69b42d]) (by decide+kernel)
def stopd6_36:=stops 40 [0x3bf00cd3c83506d51bc106507e4d34112cbc2fd6f32541c93dc214523e822e50c7c9e17e3668de11800333d08941d30e34fa3de36a8df52ec9e3dea17341065993e278f79a0893e5f52a3f8f785fadf5263f992a0e49eed167d7b71a39ba6f1592f6106186ab6118015e8628d74225074d3e8f7b466d0836ba186c1230ca0ff9,0xb9612]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 34 506 [0x108fffffd4b0fffffcffe9c26fb03d09bc3f68ea93761bdda37bb]) (by decide+kernel)
def stopd6_37:=stops 40 [0xa9d07e08ffd93ca301192b2b8467466e514392b5c12cfaad8467467a51808335d1d31487ac182e61197b02df518615b8428a67ae762fc00463f510c042aeee761ff60465fc12a6d379a08cbde2de29e9593b8250db68042adf5323f8b2a6f40c7393410a7c5e013f045caef]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 29 574 [0x4b96eeaf2a42a22357b57d5449fffffa17ff3fffff366c12]) (by decide+kernel)
def stopd6_38:=stops 40 [0x7850d9a0882431f279a73f46fe059e4943a6859acf7e68644b741188a5fd88696f047ba97e323c47e00a0449f1f73d0fe082254f804bc58d092d6f009fa4428812e417e0937a4f844a1f8065e49619a78da96f28a0bf04c9e48eabc030d33d28c041b218f97401aea7f5423fd4f864be6ba2b2bf]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 33 574 [0x15dacf1dacf91586d5b14fe7ff97ffe5fff0d9fff8b2fca059]) (by decide+kernel)
def stopd6_39:=stops 40 [0x60704edd1d43a6847001e047e0f1bf5570569d1c2bd6b9ea0cce37eaae69a9d002723805972cb1e0508fc8e69b582697698819063ee66a63d9a5bed2203df4ee110027e8de88b27d91590d48fd0c316c7d29c4fea386165c01c147e1d0e704c045b055d47ea3860e5c0260c2939d]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 67 516 [0x104998249c9041b824bc1246092b0497824ac123e092b4b091b0483a5848b820cc820bc9048d852c244c124609170493848248c184878247c123609177b090b004898695a121e090b209074b0c241dee34120609034a0f779fe7f0f77]) (by decide+kernel)
def stopd6_40:=stops 40 [0x131cbcd3658538e857806391660029f0cd69e452c10104c1fa8e186977429a740051b013ac0ed04c3e15eaae81d003f0bac84cae0835d8e0a9e28ee586c718a1d342ad53c22c0862c7800d80f87d01c223f1815f516d0fc0161533f1774147eb42622d0ca7c017e64f5468f6352d7423007a51f0418f94fcf]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 26 526 [0x1384d57093b2ba528571574d0499934126e0c24dc1a08d74a]) (by decide+kernel)
def stopd6_41:=stops 40 [0x2a30c35798d6df8eb1a7f26046b1f09f62c6ae33ea043d2c9e02c307c23801c74a3812e0941f934c5a66eaf285be8aee892e57c032f3fb60698669f55e8dfe5bca2a80269e1a657ca0432af005d69fd568fe5d7556bdd548ffb8be820c53e7d3ea9c55283fd470c000c59397]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 33 590 [0x1dd40a6b46b43cabdacfb22816435286d12d4a188954f5655e5d]) (by decide+kernel)
def stopd6_42:=stops 40 [0xd928e3a5261183f51c30d2e50538e8628061fa8c305195df2efd700b147c53d95833577434be92ad74c8d83bed5c9fd6d861376ba36a57c99dae9c1b0b858f8d5b03cd975406ab5358382e609c3f828f86c8471d60a9f19c11704e1e236a3f51c30e2f31cbcd360052ce820d18fcf]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 54 535 [0x112e096b04498259c8222c12c609672088704978220c12d6096706f096306c1610fe4125e36821ec2c21dd189d84af8256c12ae095704a98253c129608730437821ac129e0219ca7f9fc252cffc9]) (by decide+kernel)
def stopd6_43:=stops 40 [0xbad9563514dc435858655e002c5a5c34661d358dca01231518de30a63d00c188cc7cc04537e018b5cf974227eb4a8e967d906916ba7d31d19bba497d11b0c4f67cba013f7473eccac89ecbed60cadc227eb468e8a7d8da912697d14f6560cd5c6d4a22f846a9f7cbbf5f929f5813e18fd7]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 41 603 [0x18943f28610abb65455695331b22eab43c3f2cd150d5a55492c52c52d4b14b14a]) (by decide+kernel)
def stopd6_44:=stops 40 [0xa48deb4e21c1f3c8e2a3f14951248c55f9969d1d9248a4a1bcf119b63823d9107c4f3d49b3951919a77a47b28de619bde57621e299e9678bf00adcf026cec89ccf0210f3f472a1109f4b3c9f8afb0f3373f5577d9bd149f4f5210f3e339856e00531e8af9b7ecde8bb8a47dd0118dd806cb3dd04ee15ee2e21ad002c30d513a7,0x198f32f149]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 39 607 [0x524cb25ad72c5d301a85a41b0485a5259665a2996cbec8d40a191439]) (by decide+kernel)
def stopd6_45:=stops 40 [0x2d31030b28f426cec96b1934fa78b3d2a431b3967ad6a77ab54ab3a48009fc21ee5463143d49b3951ad5a771ab5f5fb51207997d1cb62d4d265e9528fce3582becdc630f5265e5464fccb587eaaefb0a67a396b79c6a0afaee65abd8a2fa812c149a4cbce2c5fe6a430faf]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 28 610 [0x3900a9021ca4051289a02896411231c9]) (by decide+kernel)
def stopd6_46:=stops 40 [0x7604c7c57d3732d2ef30a43d60c173a4cbeb0d2b04223f605be33045e932fabf27f518619bcc65e676295e8008c7e32df510c2ef317b14f4ac7bd20fd4faeaaea6875174f47f57a9576bbd5caf626ebed0a4b7a978ab71fca7d035d378460018c046003d48faf]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 33 616 [0x22acf928535f9254b4120512c84a700b26e52]) (by decide+kernel)
def stopd6_47:=stops 40 [0x7a47e78132f649da24f6327e60b7cd311d801494fda1b91494efc11e17f9ab237149488df98031f149048de6becf46e59b8b0a9ea04b829221c3cb1527c10c107e1e7ee8ffd30f9e0420fa3f318fa1f8a4b1ee6041127e3a372bb8b0a7de0c7c8bd9ed656f983f58f411cf14963dcc084384e1dec2928cc396bf]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 70 623 [0x24e242cf813de8d04f7827ac45027adac279d19ae5994279c13c64fc277c05f291a84ed93f09e304ef8275c13b6345a2104eb88a13ae3284e9a4f2eb09cf027e27e13a609cb04e78272c2509cb115484e3a4]) (by decide+kernel)
def stopd6_48:=stops 40 [0x4427a396e2d4ac7f60471a7d171cb33704d2e202a5cd6b2457d86e086387fa61f3c0841f8798f89f996b87ebd811f86c72d4f410a71d2a157bd846d87c72d678238d657e8cdc12d715f0a96750465acb6396a7a09c34ef620f63a33d042841f2eba1b956e2929197d63a7e16a8ed02582920997d62a3f48c043157e6b8bf]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 43 636 [0x2fa028940a72b1926f35d166eb45d00a72b19242a0503a1ae81490f29940a25996a5ca]) (by decide+kernel)
def stopd6_49:=stops 40 [0xb5679e8e1a28e3a3869c0bb703bdc08d026801670e9a72d0431d37d32e9a6ad3c09d35933c804ce1d34e5a0bc3a68d8b2e9a72d044841fa6ad7b843ada7d08c77a30d2bd0cf2cd7502d1f4304a3a6bacb2ea5594707e4d00c34cf4a301107b5d757109f6c23f043157f6c0bf]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 22 641 [0x95591532400a09534e2b562b90]) (by decide+kernel)
def stopd6_50:=stops 40 [0x1fb8bf08c01e841f0f8e2a37e0704edd1c23801a3c15a7470af6af40436775f27734d4e801391c02cb9658f02847e4734dac134b40c841f398440063e87e326a0481ac5d30b2e0130a109c3a38be11bf80869e716838a5bcb149327bf351085ba096bd17d8323307c58ebac78c1c510e0fbd]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 72 641 [0x4ac28bc1456414760a375ba17430a330519830a3301baba19ba85139d00a2f05119d485d0a274820a2b06c0a234818ad05138288cec61aac6050f830a1f2cf0a17014264e2b913f]) (by decide+kernel)
def stopd6_51:=stops 40 [0x45c138788d98fd470c38bcc72f38d8a10e3a58e0147e334fa8c30b5c14c65b016041f02c508a7c13b1a3d9460232f6baec2be96f95f0d310d3d4bc77d004d3c34d2f8225f6bab62213ea01c543f29f59e08e3d8ba61c5ef2cd802c28fc3a0835d4e021a79c5a0e29378a3b961d1c22c08634780c020f9f]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 26 419 [0x5258291c14860a4305099d0a33035b8268c1b06b3051981abce851781a9c2c1aac0d4e4c0a3f051ba53]) (by decide+kernel)
def stopd6_52:=stops 40 [0x8bc233d5b34767109f4e2c221f9811d0f8dd2a4021f8456f58de59d43f4233d45d4765109f4714221fd66ae1fa21ae8e29445f14f6566ae1fa21ae8e2a5f4ad6ba646c1df6ae4fed6c4dc435d6a345214be706c2e163e6c2c1ab6079886bb59657dd8cd6d8382e609c3f814f8808971d21b08a3ec153c0028c2138f]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 29 657 [0x4ae1e682b740a95cc4ad235929d2d760a989655c895ce94fd53]) (by decide+kernel)
def stopd6_53:=stops 40 [0xd0add82af04b1b3990a0798fd0dd44bb412daaded299adaa1d3b5a7704ed28bfa19b8b0b0d7c228c040449f1ed67a7ef086cf859bb645f67628233d605f90d844a3dd04ee002c5c5e315b880a9735acd3000f86f18528542215e8053144641174fcc26f30bb2c71487a0183118230f980a9675e041a20fdd]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 100 409 [0x2a5c07c2a5c14be09b7276d0a6705458296c14c602a1c14ae4ac294c08561506364b0a930ac29fc0a585478414f60a93054782a2c150e02a0c053f80a7b2b105338293c1f026cdac29dc2c292c135e8c0a775bc1afce8b0a4704d5a3120a6f0539829ac210537ade67d38a3029ad5f0a43005338974]) (by decide+kernel)
def stopd6_54:=stops 40 [0x1479d627709708abc305427d088013f7ef288095f0975bd1fd2b647d8b19469e8fe5ed6e4304a1f27842fc92ca203043356fad70fe00305978b1a1258c40bd90608dfa0f0b1a6f0c1649ac02dba7f5aa2b4c7f0c10e140b1f8414d96f00182cbc58d092c9203ecef0c1449f5e17e41ea17dad17f]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 32 678 [0x9229b910a55cb1126d06c0a4ab373635d120da]) (by decide+kernel)
def stopd6_55:=stops 40 [0x264dace451f8061a10763d79e197bb797d78e1979b1a135924deb7e9f4030d33d48c0489c1f36b04fde7de23f28118fac4ee08229f0cf509f4227e096f53789ea7d3431978838fd0cf3448f97d6d8fe887ebe7433c233d40b45bb149f5db46237846006726046b2f09f28a0c158e7]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 62 679 [0x13d5582b02acc158604be67e78561856055b82acc157e56a2aac41b36450f815760abb0055b8d815668c2f85f562b8c3648557bff85558d86cd855793]) (by decide+kernel)
def stopd6_56:=stops 40 [0x18699ba43ceb1c2b7e4962808811a9f84fa2c3934ee18ae10ee2111f8cfa6f60cbde31f8cabc12c56708c00ce8c34c5c16207b867a26e9f42ed81dee19e925a84fa1de95e80881765f9359446f00c3427acf493c9fbc70cbcd8d09ac626f18141a94fa79e3179a64e0fab]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 58 643 [0xafdbc2abc1fd7ac2b5d5f0aab07fffd7c2be2af8854f8da0aa70290ad34d7c2a7c15965615768c56159e0ad3056982b3c15968c0ab700563958563a3524b4e2b]) (by decide+kernel)
def stopd6_57:=stops 40 [0x37a3a2297dae53fd718f6110027e096f948229eddcc5f80395387ceeb841f9866f78dd80125147cf5a21d008fc49452fa43a3ff04785bc42449575824b34be111ef4021a5f5223f6821bb4143a847dd0e19bd6fb043f24d70af5e56ea1fb048a5e1c6e19e9b18443f78e18f9b19446fe413ee0fb7]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 75 693 [0x121b4485732b15588572aba960aac574c8a1ca570e4932ca57032ab15ccaaeae90729a5ec2501c759ad6b52bb58a17e4b0562b9]) (by decide+kernel)
def stopd6_58:=stops 40 [0x985d90fa3d0a95eaf85b57c8a5554faeee14e81097754f60aba53eee4eb19481e31b9454804957bcd66f8539a90f804b72c298ea0a134b8066a9180a72bafa31f30d66f8539c90f8053b14de5fa7219cd03598084e2738e3711354eccc51ec12cd806939408b1fa99b2be4730008e5cf8fd7387f3000744fb7]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 104 704 [0x22536a6c5a28ad3609ab4b402cc60948b055795724dcb9755c0a1e1f1493f81500154a2ae0a52b894755c8a3b29ac8d05715e55d5c0a025148810ae24ea05700a2c52235c6ed]) (by decide+kernel)
def stopd6_59:=stops 40 [0x929aa81f2004acf8f4929aa03e53ef051278cda0823daeae2a3dd8c34bb43ec10959f174037a29df53e804b543fe0afcf184b50448f9added12f35da3e9ccbc43f306dc037a54a297daeb1ff823c4de9141180010f99f17bbc844005c343f306de319e854b5abe16d6b914aaaaf5ebc00c3a045d3f3043eb7]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 76 708 [0x11f35dc0b5b17d5a0cbe16b6147cd48beac42fc7cd0b5747cd1586f52c2d5d2d03ae92c34ebbc6e8166e5703c2ccc3a98a168e0b5348e859f95c2d3cae82d0c16760b4b2111e342d1c1686579]) (by decide+kernel)
def stopd6_60:=stops 40 [0x1e04629d4c39ade24e721f289200485fcf8f43e51205fcbef063c56d10924ed2102098dbb1a9469da43dc93714614f208a15b6a09a7d00cf5228984131b1869b6bf341047b5d77f45c547afcd0fb04abb518615ba214af400bfa3f307ba214be8bf8ff593ba850268bb512843e9800256493b5]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 79 449 [0xaa35597ddc302fa551aad546aa8d56aa342d8caa363e16be0b6f67a621a8eb42dacc4342d9c310d8c41a11d685b3a34ed17d3b89546bb9616c68fcb0b5f0667a475a82fa33d67897c2f839f2ed24e5a5f]) (by decide+kernel)
def stopd6_61:=stops 40 [0x76a7a14676a20d747113c4a58287d00cf410c6db717db034b014ea018699ea46022c96db5fe8f0e9f4233d0482adb6bf51e14bebf341225ba7c65929f6bed2be52bdd2bd53d7ed3ef5f6bcd2bc512757832c947d7e6823116bb5de9f4033d04db61168b7545144fd]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 56 732 [0x65a0d016634ceee5fcfcf922bb943b2fa2fa1281cacf92f85f8d05f4e8bf267acf028bb862ed4f3]) (by decide+kernel)
def stopd6_62:=stops 40 [0xf161f4d0467af17d14f4ac9d5f5a11b68048cb792046a7a13e8b13abeb4236d7d680609fb02ed81fec0ef6606586354b6d08c00cf7a30d281065b1fb682584a484fa015ea004db6c1d7d22941014f5fb42acfd4413abd]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 78 739 [0x12968bee541cb2fc159e6c697cbe025f4ea6c6a329943297c394d48723b945f128723b48576a4a39f32b4be5f521ca176192cbe812fb094a53a]) (by decide+kernel)
def stopd6_63:=stops 40 [0x3c4df81b3884820b33e6b0057e8fbfd78f1fdf9e82484ee019b9a54e8013670d74ee019b8218d9ee2ee16e9ee50c5e616617a9e45c536b063c68467ac11e357d7ed1112fb518fb530cf6632f22672f110bfb1e2c5ebe7400467b510c225d5c442fefd]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 117 750 [0x2ba1462a0c4d3601a1868032de2b896ba68baae184ab92d08dcab805949d258c703b78d4b4bda5185f0c325994be1c617c774843ba14be25528325f67772fa704be5f45f52a9600541cb2fb1658a0c97c4cf]) (by decide+kernel)
def stopd6_64:=stops 40 [0x18f8c59e08e35bb115dec3cbeca08f5b6096fd17f82a78849274b08104d3d04c23d2fae39ee692c348c8489d3ed62efd141f631678279145fe0c9e2120891fa5a0995f2610fb047c4f306dc037a18e297d5391ec223de80434961641e696e9f51249f9866f799d8a60828067a297de0166ef]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 59 756 [0x43545542fd8db1b71892a05573eb558ad0cb961c8ccf6daf9bec5d87ec418ae67e4315b957afc8a45715c]) (by decide+kernel)
def stopd6_65:=stops 40 [0xf94bb0029ce4c126e61f25ec52f995c188c6894f1b5a31a7b9559b9998a35bf17280023f4b746cecd7280023f0d84600667b18698918fe3041eece669185b5b649fa4ac4d1bd8305cd9797784676c1379866f799d8a57a00231f30bb8a5f6b2770a760849db0411e10f9f]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 105 729 [0x308c20c0b3a1860f80c0707ba1836743c0c03005ff9d0f0bfb3a182e0fcf0bf327240f0f0bef4ccd0f742d868304c17ee0beb06078302c1860393a18060bff05fd83417ee767f04017d608e3a068550340bf33a05f79d0a81a9c1776d817d6074034ecb46d2fab96d1c]) (by decide+kernel)
def stopd6_66:=stops 40 [0x8d7953a3798727bc49cac3e54bc53568008e1e6093670f92de29b68efae70426ecda27ec0ef0a763584700084ad58224d4e7cd7812c040a37bc69f581123eced563fee4fa81e317c8502b894f3049ccc3e52ec012147e721f25ec5379e0c7871b59c8a7b33104c6c61a0b76d6e84d58ecc4a00493b3]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 108 771 [0x4250f2f5418863150c3f0645466a1876328799a861f9061d8d554fe214dd430fca53950c3b0c53950f3b50f76ed29a88f54fd506198f682aae185e7505430dcaede348d5d0c3312a861790d49d5156916c5ad6e1a4bb61892ab6916b9ed030ad2e9168184ea45a1f48b43d090ee4b521e1cb0c23060f9ddd7658c87d3ad]) (by decide+kernel)
def stopd6_67:=stops 40 [0xa89bcc2762fec5370f967af2a87e242e5a666d1216d6b9142fec7447a49814f26c7a2424997d8aa3d604957802a74044fc5fd14dc3e57d7950fe119e890b6d33351216d5f2285fd1a23d24814f269f448537ae7b1737828b96c5c924f0f9acd153a0fcbbc9395953a46093c087c5e54e911bf8317822ef24113ab]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 95 785 [0x17fc6202915a36862ff1281aaa9b25f945f7f59117c3c3d5a28f6bb85f10f12d178aae8d697da3697e30be94b02c694aa5a5aaa9da25f2fb152d44b207ab28e685f264ba55745b4be05fa7da1f34f343e438c0e7f]) (by decide+kernel)
def stopd6_68:=stops 40 [0x5470c35984d8a7395d50097670537939117b0e709b387369c665e2f11fbcc97b2f138a77518619bcc57601bd149f42300021a33e3f6463f845ba3387708d7a5da590a58f902b1d46f40f3c1f008d78d8b043c4df6011049f67b1b0fe087fd41f1b4925cb335d34dd744223d6054e87f632c44930cdde5cbd0162ebf]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 33 792 [0x3e32be68143e07c4b212e8c703495ef5655e7e43574e17d29]) (by decide+kernel)
def stopd6_69:=stops 40 [0x1b10d20c43c6268f673a118eea30c33798cec52bd00118fd45dc52fa29e9dc1053b6ba09bc04253e1c3393e804fc12df09779457a8f601bd14bec82ee806854a8a00db985dc8bd7dacbb87ea2840e910743e84d8b6b5c8079b63d09b16d5f229e6d1f422829d40052c26cfbb]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 22 797 [0x1236cddb0289644a0166da61e28c48]) (by decide+kernel)
def stopd6_70:=stops 40 [0xbe500c07c7dacc7f005f9469cfa7711927f2bd24f803ccbfd0ef08139f56711962f9400f1f8794682437ca0078fc5ca34bb840b33ca0458fb1cf1b2a771194ec205926bb290887660dbc663d08971d3336800b6b9c8467a666c16d3f2985743e3d0564e9ee8592a6f4db93ebce91f9cc76e33d24f803d08fc2f2ab37328d4cfb,0x103711]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 56 801 [0x13a05904a454e0163f6ba0145280aea91280522a902a49a431c56e5bba97790dabab8250d5c6dcdb]) (by decide+kernel)
def stopd6_71:=stops 40 [0x408a6a6f1194ec2042d51ac4d587e33822ee1f51c30e2f31a6e50a69d00232c3e61abcc5b728526e8236762c0cfca0018e7d36094e53dd9793798acc00a66b317314baf05dce84f30f778965a3b85aa7300083dcf82e66a10258f99c01b2a3f6561fc032f33508166748232cbccc4b788cb17ca0030fa3c13cfa6fb8232bf]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 93 704 [0x253f8609832dceba19760cb324ea0375d032ec181e75065b832cce8603832bce81806032bce85fd82fdc3a1956b73f8655842bba211d42b83b18ea1d742fcc9d0bef0e8ea3d0beb464feea0c9346486ae9d4ea]) (by decide+kernel)
def stopd6_72:=stops 40 [0x3c4feb08ca6f6621dcda58baecbea30c32798aac00a65a6d28baeb79859e62d6296d7a359de85369cfa8032f39f5ce66ac95ae33045c205979b4a2eb93fa8c30cde62bb00299ec65bcc2ef317b14bef0478b7d659caa56bac8f46bb9549f6102f42fd]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 61 815 [0x8c740a2515c90f03d290f77482381e8107bb81e0792510144b2c8b21f2c90f9101f181e01e1e07a]) (by decide+kernel)
def stopd6_73:=stops 40 [0x3c0855cf8cf518615b8014cf4c1ee16e297db3d1feb1ee16e1fabed9d8fe1c68a082dc3a57db391fecdc2dd3bec434bb68de736a0e76dd2f4f70b75d94fb66a232853b4b334de3208ba7f5084d44625463e37985d89aa254661e954f650028f149c73193f305b88ca7af4a9f651478a3e79e0232bf]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 80 820 [0x41dc8db65becb65a2f611af61fbf61e31c0f9611c9686646882397eb52381f2e646baa582a97181e1c96bebeaae27287815dc62d16256ba395dd308e07d7e4a01e2b24]) (by decide+kernel)
def stopd6_74:=stops 40 [0x4155e8008c7e32df517714be8a7a59faef4022d6f7ad0fe02131f0d75be727d003197874a6f00abcf425ce1161ea9bc017ebbf093b84400bba87fa822db5bd59c47b0e76dce6d3b868873b1d8c7b5e7461169bdea4bdea389d64fa746abc63d7651f93e9d1a379866f799d8a60828057a2ae293ebd38bf007855cfb7]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 23 823 [0x6e58967f02c8154a3dfb0972c3c587a]) (by decide+kernel)
def stopd6_75:=stops 40 [0x3d30f9e8470fa5c02f0a1f89ca9b08c00cac42d822ac7ab63d4b6b08c01a99d885a7bd491b5a5fa7bd409b588a97bac71b9af0e243d7a7bd8c342a270f9ad427f391e821895efab0e7d470f876c182e6116cbed152d0c223f605be33045c22d97da093fa8c30cde632f1bb0011628fbd]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 52 825 [0x90a5ea12d463bcb2c8681bddcc63bbb7611f033542b963b441bc96a59ec0a259090]) (by decide+kernel)
def stopd6_76:=stops 40 [0x1a5cf022c7d8f882f51e4c0a8b377b517e00533d302a2bbbda8fe297de08f16fac2a28eefab27138ced4ec22376082e626a87f18adce14cb99da598537297576fab00192a77194f4225c74a3dc4c138d7202d258f4a3d89827051f3cbd98443f382ba1f1ebd88041c8844fed1c7f3310c74f741eb537ee4fb394e80b870f9f]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 90 809 [0x1218e20f41a0f0f230f518ef2ddd5c340c6d4b401a0652d0675a315dc56e5aba1e2e496819fe482b66867d90837a00ce7463bbd2d0cf7488d628867995aed911ae50b71f961b57cf5745a2aae0671839]) (by decide+kernel)
def stopd6_77:=stops 40 [0x3c21687b904831523c22a9bc4e57bd4404c97586885eaf369e77b4d040d508fa60dbc64bdc42dad7201edd8f710b6af914f6e87d30d2e50538e8628061f30b5ca0a65d7cbac5578ce08bb87d470c38bcc69b0029c74c2d70429976c30f820a769b00146c076a4f8218e1f819e927c01e058938f]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 71 810 [0xd2b01a4e0d230069180347c086958348c95b0d1b4b0d2706918345c1a3e00d1b05f0d174b120c0d0b06838335c19a60344c1a1e0d1320c344d181a1e037a368342c1a0e0342c01a0e8c52242]) (by decide+kernel)
def stopd6_78:=stops 40 [0x86753e89ca7b0d100cedfaddf7a8136b1150a747b3a53002ccbed6d2d64b5066a6f1394f61a2015dbf58a5af6f7e5a9ef56f7bf1ff5051adef7a3faf18c4de1a233687e03532f10b44bf4315411518804f769bd05d04e55fd5716fb5716aa3f9e5e34de82e8273e95fb5316a23ffad4ef]
set_option maxHeartbeats 0 in
theorem stopl6_78:stopL6 stopd6_78:=stopg6 (stoph 26 843 [0x12c0b2e5da029b0360590da14b48254b]) (by decide+kernel)
def stopd6_79:=stops 40 [0x85acf1150a76d6f04546755b406a65e216822a83a8b5d4de0106d979abea4085920d88aa6f088013f0b53ec42d30d2fea7c14ee83222a97f50cea3e89cb1fd49197a5f8447e2727d85a8ebd4e7885944befcfa9623b89ca9f08c00cbc42d8833a811f278440062a8085f88a885abee08a8cea7d04216df]
set_option maxHeartbeats 0 in
theorem stopl6_79:stopL6 stopd6_79:=stopg6 (stoph 45 846 [0x657699aabb4dd922976c0a132e58b054e4b02ccb9612c96a3f6edf2e5cfe4500a9bb]) (by decide+kernel)
def stopd6_80:=stops 40 [0x284b9c3d51bd0f7f02a5ad402f2b1efc0a95ea297951f4230058f87cded847d3a77887e619bde67629820a019e8a4fa1180010c59f1fb5f0fe1180197d80430f99ee0446047e619bcc576326295e805e54722fc64d420674bebe1a84e445527c230032f0b55d6216986d3df04b38460065e833a8454fcf]
set_option maxHeartbeats 0 in
theorem stopl6_80:stopL6 stopd6_80:=stopg6 (stoph 27 856 [0x24bb5a1f1d745ddad0fa02c9ed972e65805b76f96259feca459]) (by decide+kernel)
def stopd6_81:=stops 40 [0x1d92f269b5da6200bd57308c00ce4d301369b4c40c2cc84c9b89098b5a79785bc7358212c9b5a35824df213b9a54e801323e67088013d04b6da4408592105ea3a8460065f818276d9d42ed0569b3857aef4167909dd00266700cdc11666701083d4fb7]
set_option maxHeartbeats 0 in
theorem stopl6_81:stopL6 stopd6_81:=stopg6 (stoph 143 858 [0x132c86872097b405965f09451c5689564508e294962b0ccb286381cc64ab90229ec96227847263104912343940148b9e25712fb328ae4a68e4b908a9c431c0cbe8cf229bac8686381ca2f9273259cd20d1c71195636db71289524dd4e0153]) (by decide+kernel)
def stopd6_82:=stops 40 [0x34a8d0026c62ca9acd2ab40099ac230033334c0459b1858a131ae613a9d851a6b08c00cccd301426c634ab9a25a7b34cac12eb26db4c6669b58269680765b9db1a3b34dac134b40426a64f8a9cc9b484d1ec230033934c04da6d31030b321326e24da17af9]
set_option maxHeartbeats 0 in
theorem stopl6_82:stopL6 stopd6_82:=stopg6 (stoph 289 879 [0xf9963b181a08e1b40804a11c740d291286dd0d29a483a2500d464bb32d09538a8613c59252725cb4aa0d8b854e6940312f140322cf14493d2a8c52014d94a99e2522868749249d436086dc86840cb38e065f44a12aceda3142597c2f9150ae52950d05f14b1897b0e658497c914bce3259cd7b0d19c34971883520aaa17d3962,0x92a975308d4a55081b4519a8cd50d52d49618e59131d938a46a803543696aa2aa13b19cc749406c41a735d41809b18e338187c9052c0a6c03e07c44a1921]) (by decide+kernel)
def stopd6_83:=stops 40 [0x7810589f67d03b99c9098cf023e33fa2ca7c058404e93f75e927c0051b0082758bde333847277e1c002847e0d1a71a53c08f8cec195858a8219bb33608222b59d4a73341195bc4d6fab08dac032b0bb607fb3032c311ad8a1409a335846660ad3630af4909cc22b3402cac8fe3]
set_option maxHeartbeats 0 in
theorem stopl6_83:stopL6 stopd6_83:=stopg6 (stoph 177 912 [0xa0503f221f74bcb797862c12740a56a2e82cb5417f57512e85ab2dd2f58f42101658996581f27396a958a0850e31395392d38938a3e34088d658517ca42a4ea66a73344555b58f134ce863e430a2af286046a1a712b283a918aabaa96d42b520050c14b688394e07d4b686051281958ae53dba7aaaaa9898b2c98c578ccd6efb,0xf95ab]) (by decide+kernel)
def stopd6_84:=stops 40 [0x16ca9bc30cc7810919f35af48bb84b4d4e0834d99df2e10c15e782c4f9b9e987704a0af0d3667a0119390ba281fdb1d069aa80f1ab3be5e41e087c11f8b7407981f13c81bf4ae817a51de41a614fd481e293bf1e4333a008e4ebcec37b2e73c176d4e08f9539d032f2cf18aea8ce11c0008b1f23c682c4fa7]
set_option maxHeartbeats 0 in
theorem stopl6_84:stopL6 stopd6_84:=stopg6 (stoph 164 902 [0xa1e20d0e9f2731068d6a5eea0bc3a7c9d16833548687db55d164a703a6c0ee7dd0e834874b83a4c1d360e971b00e7f07498c39b1923a19ff7ed074583a1c12eabc64807479d1074580e8748aaa99735dc29a073b839bd2aaaeb0a87418cfbb21d0690e7f0e8735b5873d839dd21ce6039bcec87e728680b00fa1d5943650e81f,0x1290c30eab074f9d162c3e1d4e24d81f0eab074f830ea306ea8ed161d560bc30ea7075183e3]) (by decide+kernel)
def stopd6_85:=stops 40 [0xc137e065862fb9807a63ebeebea8f6be6601e98faf9af8a7bf4d729f42136fc6a54008ad8fa3797a45947b29131e788da7c6723f62f0b158f043373f2723f4de78ea5b3a8ea6f3cbded9eda51bc23800f353e03e5617b539cf5c74759818ce11c00276e4ef8e79858283cbd6d9ed9d378799ed3c08b54fe7]
set_option maxHeartbeats 0 in
theorem stopl6_85:stopL6 stopd6_85:=stopg6 (stoph 66 939 [0x5814235b6635d12ab4c0289535c5a1f355d4daeba6ea18a87c4a014e5643e42b21baa582842a56a89d4ad43e1ac55a9d5b6b4bc0b3a1340a1f12a6ea3ed581a9a4ea]) (by decide+kernel)
def stopd6_86:=stops 40 [0x8018adec5c4efc08705e26f00bf687c874621fdc12554f7cf65e966c7cd04a9e019e8218db6e0dda3ea43046000e955e097e537807cb40d38c43f0571a79fc93f17b0a54cf0444acbc9949f8218cbee10cb8bda1f8aab090410c3e4f7c9445b2c8dd684c9d3f54f0ee0107cb1f047e8dcf300b13e27d08dcf179b13fa6010faf,0x1f443f]
set_option maxHeartbeats 0 in
theorem stopl6_86:stopL6 stopd6_86:=stopg6 (stoph 49 935 [0x369dd4e96cd8c3b6c9d795ab186fb318686ad3403e183a2f496876384a4537a4b43e7965994c95ba4b43b0c1fc95b25bc74]) (by decide+kernel)
def stopd6_87:=stops 40 [0x7d54fc665095c6053dbea89fd86c7b811c3c66584aebac60c0b170aad53df4cc0862af4c7b887e1466bc03370431b3bebdc589dc1262a5fb6d43f17bb0e8ebfac3f962f17b08d1e0931461f4fb6b0ff518619bcc65e67629820b819e9108047e297de44fec6056e0099d1f92be05edf445f3f9c0bf]
set_option maxHeartbeats 0 in
theorem stopl6_87:stopL6 stopd6_87:=stopg6 (stoph 33 951 [0x40ad765bb2ddc75a9d819aec152760a9d36ec146da743e01425d]) (by decide+kernel)
def stopd6_88:=stops 40 [0x1f5308dc884d207d5e27f6f21f643f9109a607d5e2af18fb29bc8853252ddc1f8218d3c7d51c50fdf5ce78218d9c7d6b21bb060b98465ec137846b1f58b5ca0463e11a8fec35708a7c11459f702751f844009d822f61196ea332a046776e6baee5b8af32571994f6110027e51012bf6de302bf]
set_option maxHeartbeats 0 in
theorem stopl6_88:stopL6 stopd6_88:=stopg6 (stoph 48 952 [0x18a1ff002a164029b9028948ae896538e59b74dc94da771e6c9512d0e8294eba2b1d]) (by decide+kernel)
def stopd6_89:=stops 40 [0x2f3958a70414639692cb066d2bc00470f30d9e62eb1829b68cda6f7db18b9c117aa3787f877a978efb6727f5d6304ddb692c937847000a3b939b0b0b0559c23800139389faac077b0676c4cb6ce1e6db471db3861a810918c3e6b505bec055b33bc69fc9811a09840f1809d607682187c5e842442f7]
set_option maxHeartbeats 0 in
theorem stopl6_89:stopL6 stopd6_89:=stopg6 (stoph 28 655 [0xf07077f9d0f03078583c1c1e060eff46077f80e6b3a9d0ebb077d83add2e97a4ea74]) (by decide+kernel)
def stopd6_90:=stops 40 [0x118cbd5c4221f99ea9b8648c6abbcc02c76192a5e242d5a302a5ad45242a5e80121187c5e61377bbbc336800fba8fc41466d0f580c55e00bd5040a4fc44462af00bfe87e119e890aed18152bd45242a7d121189bc66c227efba1fcbd5875691478114bf90c56eb035d3ba4c96fe03142f55046bceac9bea3860e9c00219313ab,23]
set_option maxHeartbeats 0 in
theorem stopl6_90:stopL6 stopd6_90:=stopg6 (stoph 60 962 [0x3a02510b6ca75dd5db08b48f1bc53dee86510a6926583daeacd5a08217356ba23605043ea593556c62d95a3a3a13aa6ea]) (by decide+kernel)
def stopd6_91:=stops 40 [0x7df4fa119ebe7400267a3529f4033d28c04142d749cd3e872850b75742f2142cf209f85b6a43a7d00cf523010deb6d748ea37acf455509553e84a8deaba9866f315dce14af406e47e29abb85aaf61c69f401463fc93f58bb849afa3129f8b3ce5f5f7c3f8004a7e7285f6dec7f60756bf]
set_option maxHeartbeats 0 in
theorem stopl6_91:stopL6 stopd6_91:=stopg6 (stoph 44 488 [0x9d8c0c2c6ce87958588620d275d0f2b3a1e5e4754950f2b25a879395c3c8c3ae9650c3c8c3a1e3e0f1f2764]) (by decide+kernel)
def stopd6_92:=stops 40 [0x5c086ba7d04fc69bd5149d98366004b451f395451ecc2e62979e08f17bac3cc4b52043e776fe1ec014637c93b58b98c4a021bb7cd8212d63b30cd6632f4e672f276e62a18047a617598bcf0478bed64ea90233d14d5d42d5791814fa00a31de49eac5d6df57d1899cbd]
set_option maxHeartbeats 0 in
theorem stopl6_92:stopL6 stopd6_92:=stopg6 (stoph 107 972 [0x13a055713b21e2eabbb8611c0f4ebbbae81e1869c76d8145864bb6d3a1ee82d38ecfe2c42b815d4eab8843aae9d5704ecab83a189d745702872ea0d3a9c740a1868974342eaba]) (by decide+kernel)
def stopd6_93:=stops 40 [0x57a482ee805159bbf7a1dc20a96b515b98fda402e2d3d7ef0f7082a57a8adc8fda3ea66a1b597714d8410f9bdc487b00b145c23004256f61fad06768ee02c02849c2ee9fa510893d0e9f9d1b10d25c3a5c2a5c190e7bf2a77782fc695d1a3e37e08f137a450460055e09e7b01aef7]
set_option maxHeartbeats 0 in
theorem stopl6_93:stopL6 stopd6_93:=stopg6 (stoph 41 977 [0x5a755f146ab15a755c358a353dd0569a9438c3286eb16ca2dd12c722dd715975d]) (by decide+kernel)
def stopd6_94:=stops 40 [0x6bd8fe60997dc884ea3f1af04b7dc78fe13a81daa10fccfc27580ed0a3b47c3f884ea1bba0af087c2e602750dc7758846dcf73180e43083727aba9010f85c7b48c148233123a30807c527520d1f049e240f15bbadc9f4b127a3b9856e01bd14bec82ee804c54a8c306dc037a28a297db8d1fd417d0028b68fb7]
set_option maxHeartbeats 0 in
theorem stopl6_94:stopL6 stopd6_94:=stopg6 (stoph 43 981 [0x25f5507c2de235cb028965d4ecb26de2f3f18e80512cf3efd4ba3badd765a]) (by decide+kernel)
def stopd6_95:=stops 40 [0x1413a8f5fdc223804ea3f48f1eee85743e3d7f5008085f927948aef7363fbc4feb04ea37744a28ee35e67ecbc93c2751f8d799fa37b060b9851b2fb994b97088fd816f8cc1170a365f72a4fea30c33798cbccec5304155e8008c7e31de146293e84400c0a87e13ad78518ef1af48cbee4c2751f8d7a44de16a13abb]
set_option maxHeartbeats 0 in
theorem stopl6_95:stopL6 stopd6_95:=stopg6 (stoph 37 986 [0x48ac7286bd61050e6b0e6c038144b2129c0e1f5cbd72d4b]) (by decide+kernel)
def stopd6_96:=stops 40 [0x1859e62d6291fe536802db65fc11e2df59670b55ac38cef0ab7f94fb20a7519cc2b723914af40303a3f0e34fa00129f239509f5b04eb6fa1770ed1af47e6137605f8f6a1d300b13e2e7c223700a8e88c822e5f9a091d188c7c6f30bb34143a8ca5cea9eba141127d3a006bd1193f9813abb]
set_option maxHeartbeats 0 in
theorem stopl6_96:stopL6 stopd6_96:=stopg6 (stoph 66 988 [0x1d43a9d74750471d35b143fac3f18ea0d8b1de05a0b040a1f1289392658c55f0915994520ab9ac3f22]) (by decide+kernel)
def stopd6_97:=stops 40 [0xff62fc00a6073e3d989793b7bd145f8f6882a3d14c0e8fa0182c11f07de048a90304a374d142910914304a775490916eb74a97468fd69742459f95099e884a980873c2853b914a847e16a9d871a284fcc26f313b149ef04785f880d643730c9e632f32b7d68a65e20a002acfad]
set_option maxHeartbeats 0 in
theorem stopl6_97:stopL6 stopd6_97:=stopg6 (stoph 54 992 [0x750edb1dafab1d40eaefc57d785d7a505eb02a94a31d49d569c745740ae3b18ea]) (by decide+kernel)
def stopd6_98:=stops 40 [0xc1a9fdd887f0075a58f8ee323c0b14002fca54126fdc5f45d4b2b7009fa6a99caef75e7fbad0fc98c4603359bdd593fbccec5304155e8008c7c527db008334f99c22004fc1269a378014d2c7cdeea437d82ca1866f78dd806f452c52fb74e3f84248327e619bde57601bd14427a1fafd]
set_option maxHeartbeats 0 in
theorem stopl6_98:stopL6 stopd6_98:=stopg6 (stoph 27 993 [0x1c1b5d0fc7abbac3e1ff7eb0f8b0f8bb61f5e87c58b765d8c]) (by decide+kernel)
def stopd6_99:=stops 40 [0xe1de87ef14fa08cc5f20a2a7a004b0f99e427740018de4026ae6f65dd0580ef3e373b1789fdda8bb30fe08a7c21f179c7a847d602eac6e586a9c019eb06232875ea6e9aee064b95bfeb861259acef35fa9da6ba80064a97c633d08971d0a968b213b9aa44a853a6abd001a68fcc057a1b8467a152a2c84edd5224be9615d0fbd,0xff]
set_option maxHeartbeats 0 in
theorem stopl6_99:stopL6 stopd6_99:=stopg6 (stoph 50 590 [0x3e9c3a1f460f9f07cf8d8e9b08e07201f162c3e6c1f260f9b5b0f9707c983e1a1f0e7f5aae52b4986ab355a1f2f5a1f1e1749a1e1f160fba83e2c1c87c]) (by decide+kernel)
def stopd6_100:=stops 40 [0x2425dd93f60f61b5bc4b740c121f17c028447efbafbfb93ec808c207850f87cdf4227f7723f956f243f90514f8469bea3f7d7909dd0006379051ab9bea7741c961f1bc01844200c547f002afbeebefee2fb201043e1f4033e9bd364227f76e3f9bd844fdfea3b8fe916b7a3b97d90098fa6c85da1fa06008faf]
set_option maxHeartbeats 0 in
theorem stopl6_100:stopL6 stopd6_100:=stopg6 (stoph 93 1002 [0x3a8ea57aceead6fc974925a58d32e954a9ba05b2ba4590dba9c90da73dba6c54577d96e53a2e5d3705175d234ea15ca7235276cbb2ec08d028a51d9b50dc915202cbb3aa8dc80512c9b]) (by decide+kernel)
def stopd6_101:=stops 40 [0xc5d3d54d454b40a942a14bbf46a55f4c2ea3ba88469e4c5d5ec80a96ebdb727ea9a3f983df72f6c063ba8f28370549f1d4c3171dd53723731d48b47e615bc81dd676db70457af3f211b0d1fa0d0c0f8dc22003eb43fac2ca10f8dc02d8a7f77a3ff447bd35b908146d1fc8789f]
set_option maxHeartbeats 0 in
theorem stopl6_101:stopL6 stopd6_101:=stopg6 (stoph 114 1014 [0x203e101b095ca3a451d82ba202e752c6ba1ffe755c404c1ff63d515c403c201675463aaee88098403c200e100b3a47cd747da74638ea258e8200e1d8c961ffe4e84b0ffb08cb251d0ff708018fd43ffc1ff61d00ff303b857429543fddba343fbc1fe60fef3a31c75d0fe302b87f583f9ced3ad4a8af1fb5d9]) (by decide+kernel)
def stopd6_102:=stops 40 [0x28404a6d0d34db440396f01419790ba0698ef1e327965ee229bc25478db39846e90232f0b55ac38d6f58b3849a0b3a6f08c000997bab00973d0509bc85c227ea4a3fd0589dc227f6034d775231fec1ef420253e824db5be01c7f0b53ec97c38d7dbc7178a2f0c7f25f50bede08fe6108d39f6dcbd]
set_option maxHeartbeats 0 in
theorem stopl6_102:stopL6 stopd6_102:=stopg6 (stoph 59 935 [0x64b0f86c40bc840ac2b775aef34560ac16204e743e2cb9db8612dd7b5a0b0b79b36204e1023020462def734de4ad1497cb18e3a9d57]) (by decide+kernel)
def stopd6_103:=stops 40 [0x2c27b0833b60848d41f1e74300cb3e375901e8eec0d7820cb5ceb13753b825bf4308a770501a97ccbd42fb7b23fa468443f300980162d1f37bd71fc22002df4fef543fa460264058453e15e29abbde987f0af08a7c34c2c51f857d85def445e78fe611390b8465f79ab5a92a5e5a5e4a6f08c00cbec069ae7a0a46ef]
set_option maxHeartbeats 0 in
theorem stopl6_103:stopL6 stopd6_103:=stopg6 (stoph 64 443 [0x41f41cd610204e0f8b081180f92c3aac1b0f92cd87538361d461d3681040cc31c41db881612861d102f274d0c25bb21b0e9f06c40cc1f102317c9b]) (by decide+kernel)
def stopd6_104:=stops 40 [0x1408a6f4ad46135f4c8d077d7727f5ef92046a7e13e8b1770934fa09636738342e14fcd850ced1275427d40f13f43f1ad5ce0824d41f3696a8a3a776833e8057b69bcc8d077d7727f4f609636738342e16883590ef43f0410610a7c9e38e2768ee11800133b13f40ef2f6106186ab61180012bb123c0fb]
set_option maxHeartbeats 0 in
theorem stopl6_104:stopL6 stopd6_104:=stopg6 (stoph 33 470 [0x104a387585678257c3ad19a8db133cdf61eadc6d86183bd81dbc1fb9484a459]) (by decide+kernel)
def stopd6_105:=stops 40 [0x47b5d0e10f34ed0502e11e7cba686a17dbe90fea02259e96ba3628447e7665f6a30c33798cbcaed40a67a4f62fc00463f510c2ef317b14be8a7a565dc3f57dbe74be53dd45f1a7b5c14af4207c0aa09dd080d3f20141ad50857b2d34ee00bf2d58134ef7c297be9fdeea0cfa6f042cea0fed]
set_option maxHeartbeats 0 in
theorem stopl6_105:stopL6 stopd6_105:=stopg6 (stoph 19 1037 [0x484ab13643691291c02ca02ca]) (by decide+kernel)
def stopd6_106:=stops 40 [0xafad1f423005813b3e6ee5836d409d99da0db53b8460061553b08c00cf529d6e821bd5da3564aa9f606c7351ecc337bcaec037a2904dd3e846001cd67663214e81098194f626e9f423000848639f3b7031d0118ca3d884863aad8208f0e13e4f1094cb47b08c00099e89fa077a7d3115ba092dd9b442431c3ccff9]
set_option maxHeartbeats 0 in
theorem stopl6_106:stopL6 stopd6_106:=stopg6 (stoph 30 1041 [0x2028953921ae91cb43525a484700a254ec0a254c0aec3f62ed29]) (by decide+kernel)
def stopd6_107:=stops 40 [0x4fd8176c0ff6077b185d855aa58416ccef1a7d628cce11ad7b02dfd186812c3e67c033e8057de9bf009ba7d5ed0ef43fb819ad3efb51aec121f8460014766e6da86c3813ba1093fa8c30cde632f33b14c10500af6c0a4fa00ced1f8281f40cf8efb0087a4f99c4fe0751f89bafbc85fd804b0fe7]
set_option maxHeartbeats 0 in
theorem stopl6_107:stopL6 stopd6_107:=stopg6 (stoph 38 1001 [0xf883185cfa96c41ac86da228636c418d3ea20ce9f50fa106329f503baaa5753620b63620ae0417cd1c9]) (by decide+kernel)
def stopd6_108:=stops 40 [0x30adc10a67a33e1768619049bd2b5137c2ed0fc2300304fd57b01e563c60f3e841615bf4024776027ec5fa0105d9f338cf8ef0ff6008f97b81fe9be85ef20ef613426fa3f0ff63ec1e2cf0449a97c3fde21f84607fc662f32350456e3be4b2cce4fe6ec233d1b55ba0888d7689b9bfa3e8efae70426e50fed]
set_option maxHeartbeats 0 in
theorem stopl6_108:stopL6 stopd6_108:=stopg6 (stoph 37 1050 [0x141286eaa912c904dd959d6c435c769140ad437587c0fc83a2b8f1bfff10687900d09]) (by decide+kernel)
def stopd6_109:=stops 40 [0x232af315146f04f31a3619209aaef232b1d8648255e011950fe3296844b4e8222372d27b50037f53d8c2985ec02347800d961fa8a08adcc12cb33cc376f9d08cf42256e822236da4f63f450463f04a97c53d410dbd60455e7ccf7e697e2903e90469042433f02288232050429bcc26e282ed1ee860f7]
set_option maxHeartbeats 0 in
theorem stopl6_109:stopL6 stopd6_109:=stopg6 (stoph 66 491 [0xeba21460f8b29fe7f109b084f8426c4fe20a610970621874341c19660a4708499588499ff8211e107f4abb2fff5bda1e148e094b08458421c20f60af877f830ec083f9588438af883b80420c20fe09741d042b]) (by decide+kernel)
def stopd6_110:=stops 40 [0xf1a3d80f2b8f8c1d3e860b0b2f1e566866f7eec82b61af84618706138c230c02c5829508c3017560bcd97b0eb3b61b67a4e2c4e165e972118dc3654c022580bf65e36ecef404667bf562c0a80414b02371925e21a09c9c34d88e7518dc434132f4730bf004b2d028ca4ebcec4213000fb7]
set_option maxHeartbeats 0 in
theorem stopl6_110:stopL6 stopd6_110:=stopg6 (stoph 54 951 [0x857872eb2d481ab0b441cc211610af242dd65a244d0d87d59ca6dd765a0dd589a91b63c410c4fe2116421560428c214e0f8b07c10a708518417c078783c2cebbd6a44b5256ac8d24]) (by decide+kernel)
def stopd6_111:=stops 40 [0x3b517e00231fa88617714be8a7a565dc2fd37f26f4ac53e846b7a8525f427df50933454fb05a9f98da3db8c2a1daa2728bf0c531b63a1850c566e76a11018a1628bfb08817540d920c5089439ea3f0970bf087c5e18a6368d0c2862aee76a1fc36459d9ea728447e1b22cebea728bf97f]
set_option maxHeartbeats 0 in
theorem stopl6_111:stopL6 stopd6_111:=stopg6 (stoph 52 1068 [0x8cf99f162e4f3db9f1d162505c86ccf9b0ff9cd0dc63ab3e01446d848b0e1af3f9f03607]) (by decide+kernel)
def stopd6_112:=stops 40 [0x262e6fea293b9a08cdde207eaef802b9bf399ca772ad500c0cdeffd3a8020b56eb2ff5398c293f30cdef33b14c10500cf450fd58f1abe8288ef818562c20b6156f266e5629dc235b7609dc234d30c3fc95bac345477306dc037a23e291f4237a1b29f6a30c1b70012628fbd]
set_option maxHeartbeats 0 in
theorem stopl6_112:stopL6 stopd6_112:=stopg6 (stoph 71 1071 [0x82be3a0c87c44bac3e62a8d89b1616f1d16ec64b39a174db46d86d3a2dd0fa169dd0f98a87c74966bb5f90f8636c5d19369d4e2]) (by decide+kernel)
def stopd6_113:=stops 40 [0x3935e2425137bad0c186137989d8a4f6b1343370bf55e11b58a1f1bb109724294046958a3f54f26f3197999bed4533710500cd662e628f509f78905e1dc27de35782f288ee562ae468aadc27cac53bf234543f60b021f07a68d86159bcc65e666fb514cdc414da805810f97]
set_option maxHeartbeats 0 in
theorem stopl6_113:stopL6 stopd6_113:=stopg6 (stoph 123 1074 [0xffea56281ff5da72a6e3125607c0a72bffc364a1d15d02b8ec63a90eba3ae83a90838c769a01f169d1611c3c1a19f76da1f00fba2c0300f96d2710e86f0f821d0f168abf2321fafbb4d673721f4e21d043e1f976f]) (by decide+kernel)
def stopd6_114:=stops 40 [0x3024223f3b33f438c30d1ef41466f80e8fc2fca32fc054c030880b1417540d9229308943f18530c3708971d12128d5a28ed58f4484a32f82d27e636c18500ca88f6e613f98418b791d804e547ef7a28bf0c510543d001b2a3e118e844b5d12128db4ed47e8a08c7c934a2bed3e1deb14087cdda47928f7]
set_option maxHeartbeats 0 in
theorem stopl6_114:stopL6 stopd6_114:=stopg6 (stoph 99 1077 [0x3691c5251a1f8c3605afc62911b6e8bf2a26cac5fffe51ffee521533e8312a160b9f0d8b029154b2533e2c16207567dd0e55b4c5235f4d5921224ede57c4a9c4d4a3b6d16050975d9]) (by decide+kernel)
def stopd6_115:=stops 40 [0x8ba111fad187eaf781a0fec0795c7c60e9f42920b0b0c32c144e308c300b160a54230c05d582f365ec3aced86d9e938b138597a5c846370d9530089502fd978dba4087c762ea81b2f10fd80f2b1d6860b9d20b0a18658237e848acec19586c84676c16b0d9441320b5c0b4418b11a3d871844b3d24d08bf]
set_option maxHeartbeats 0 in
theorem stopl6_115:stopL6 stopd6_115:=stopg6 (stoph 57 1093 [0x1af688039df4b64966fd0d0f87e5cbfa1b2e586192e586059612e58073b5fd0d0f958dd7f436587c039c202cb910073a58a584a8f8ac]) (by decide+kernel)
def stopd6_116:=stops 40 [0x1a0d043e3783b608fc795342ee9c6f137b07948a0dad1b53b979adf83abde0dbc4fab970729ec9c513856f6ad789dd7260dd3de624d47e17eb7ad1a3a2bc47b606ac119b948b12a7747b59f0647bd608cde0d49453be0ba60aae6fea59a982698227bbfad683341289bca1bdd303eb277251089fbfd2cd7f]
set_option maxHeartbeats 0 in
theorem stopl6_116:stopL6 stopd6_116:=stopg6 (stoph 57 1096 [0x3a1f675fc1aeeb02cc6ecb0287cb0f753c6cffffe9a83c0a77fac4b2ecb12ccb3dba07cabba3a12ddf6e84a405957]) (by decide+kernel)
def stopd6_117:=stops 40 [0x8550dbd18a53e9508467b09e909abeb13a6d28f08cf612d21257d7ed2cb44695f611d3a8b68467a7ce908abeb0148121088fd34610d099b0829df094fbe18469f60fd73d3df06af4eeb9b07a9ef316ba3f5a52e0e969ed23c227eff51f47f5b3088fc8bd6957bc210fe152a142dbd0f8f446f07d3ef627b47e236e8efb]
set_option maxHeartbeats 0 in
theorem stopl6_117:stopL6 stopd6_117:=stopg6 (stoph 51 1103 [0x138ae31d4e20f77164697c0f0be1e3a3b84700b2eba05753f6cffcd41e90165d5790411c42]) (by decide+kernel)
def stopd6_118:=stops 40 [0xc1b7d082c22fc068087c6f0ae90aa985a98569852440b84e84d520070a87ec0232f17540d98c8fdd3061378466efea6e2842a7b9860826f47ec1531bb297088fdd3008cf5fb42fd7d1b74f2242119e8b1a316a429a7d22308cf58ad7d8512f21182de282a4fbd]
set_option maxHeartbeats 0 in
theorem stopl6_118:stopL6 stopd6_118:=stopg6 (stoph 81 1055 [0x1ff11a22b60581f99622ae116308d899573edf0daea97cfb4dbb2c1d1d46e3258788515da88af8456c86b4454c95c822ae8cffe7ff4e20f10e34bb886f8454cac114f464ab7474f2da57c]) (by decide+kernel)
def stopd6_119:=stops 40 [0x91c225cb70cd8f5544225a760036e1127e391218cc5a2c6c62d6429b3d7ceb15abd010a2c73182a5821500c0ed854b06dec6296618b213d909acf589d96e17a80425b118ccd884967afad2cb67af9d46957a0211d8d630b6a87cec84567a17e2997b16a3f62714c5eeda0234bb01e5500d0b7]
set_option maxHeartbeats 0 in
theorem stopl6_119:stopL6 stopd6_119:=stopg6 (stoph 96 604 [0x119b7ff119308c384465c23260f4221e108f08c795ddcde23161187414d11832b0460c33fff117f07c62b8c7445ec9c75588bd81d11772bba3b053508b7842117307bb817862f88b783c4be067b83d5867b83e31d116b4608b5803e6dd1622be116707d0e820e60299d21f]) (by decide+kernel)
def stopd6_120:=stops 40 [0x21751fbd39810d46e00dc50f4c540a93e1be1cb216d9dbcbb39c3767786b3186ca5c5b583e798cee16d0fc42dc11571805c3556ab0c91e172910b61aaabb76bc3c2d72192612c56f9b859577791358e442d822ac60161aaaaf0c96b5e0648f0a8816a00b76c4662a9844b1ebeb5bbd0017e282253ad]
set_option maxHeartbeats 0 in
theorem stopl6_120:stopL6 stopd6_120:=stopg6 (stoph 162 1122 [0x8479ce823c611df0ad88ed8472c92b44148475c23a60471c9dcbffb3456c473c840f2a5f772f8fda88e58e55a274471c238657011c31faaea48d11af13fcfa88d5846fc846ece88dbad88d992be1a009e11af08d58495a082b2c6fecd772f8bea97c5dcbeeefea234657db654608cf8466c2ee08d3bff88d1bffa0119f0232e9,0x21023e628e0623d6102e0668e88f784eeae902d8c0c270680ba23d6569c2fa0f1248d11d713fbda88e9]) (by decide+kernel)
def stopd6_121:=stops 40 [0x69b421a7d350fc057961b13e20d46170af36efa733d66e1a660021a7d27c2f0af0b160a55987ecdd08d99bed7730fad40217580b166e4df1929cc61ea4002c583118a64f8215858b1bbe5e17d5bbed4c1b8a8162c90c25950026f60c4650a658856152a10a806076c2a5436f51862960ebc2c5430030ecfb7]
set_option maxHeartbeats 0 in
theorem stopl6_121:stopL6 stopd6_121:=stopg6 (stoph 114 1149 [0x4143f6eaa60aad0c703891a1f0582b82c40b10e803768c7287f6560aa4569d04a1f16080b26883dd20da2b968d7644a8581f520b244ae807abc60141d925baf0b456b106ab01bb005902c62b81e2b1d7641d]) (by decide+kernel)
def stopd6_122:=stops 40 [0x4a2c78ad01dec2e9ab760ba2c7a2c2ad031aa12284634058b376cb6087e52a112d0c05d4f86e42ea2f30d36042d44e222a10f85fa15b86c8b0b1ee808966f88ec10fc58d417e496cbe154223f1bf42512ee55ba19bae99eec17453e8b096818d41228f7602e2cbe15c2218102a1fe80db087c6e22388a8fba18043e3701886bd,0xef1e5606fd8]
set_option maxHeartbeats 0 in
theorem stopl6_122:stopL6 stopd6_122:=stopg6 (stoph 61 1157 [0x39ad5017b1b8d03f16b2e47705405ec1f0f8b972a5a239a05020b4810583389a1b972e405ed2e40f9dad77dc914d22dabda0286c129202f698c2fa]) (by decide+kernel)
def stopd6_123:=stops 4 [0x3becdc9fd5db013763d783ca10fb7]
set_option maxHeartbeats 0 in
theorem stopl6_123:stopL6 stopd6_123:=stopg6 (stoph 5 1163 [0xe5891ba5d]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0++(stopd6_1++stopd6_2))++((stopd6_3++stopd6_4)++(stopd6_5++stopd6_6)))++(((stopd6_7++stopd6_8)++(stopd6_9++stopd6_10))++((stopd6_11++stopd6_12)++(stopd6_13++stopd6_14))))++((((stopd6_15++stopd6_16)++(stopd6_17++stopd6_18))++((stopd6_19++stopd6_20)++(stopd6_21++stopd6_22)))++(((stopd6_23++stopd6_24)++(stopd6_25++stopd6_26))++((stopd6_27++stopd6_28)++(stopd6_29++stopd6_30)))))++((((stopd6_31++(stopd6_32++stopd6_33))++((stopd6_34++stopd6_35)++(stopd6_36++stopd6_37)))++(((stopd6_38++stopd6_39)++(stopd6_40++stopd6_41))++((stopd6_42++stopd6_43)++(stopd6_44++stopd6_45))))++((((stopd6_46++stopd6_47)++(stopd6_48++stopd6_49))++((stopd6_50++stopd6_51)++(stopd6_52++stopd6_53)))++(((stopd6_54++stopd6_55)++(stopd6_56++stopd6_57))++((stopd6_58++stopd6_59)++(stopd6_60++stopd6_61))))))++(((((stopd6_62++(stopd6_63++stopd6_64))++((stopd6_65++stopd6_66)++(stopd6_67++stopd6_68)))++(((stopd6_69++stopd6_70)++(stopd6_71++stopd6_72))++((stopd6_73++stopd6_74)++(stopd6_75++stopd6_76))))++((((stopd6_77++stopd6_78)++(stopd6_79++stopd6_80))++((stopd6_81++stopd6_82)++(stopd6_83++stopd6_84)))++(((stopd6_85++stopd6_86)++(stopd6_87++stopd6_88))++((stopd6_89++stopd6_90)++(stopd6_91++stopd6_92)))))++((((stopd6_93++(stopd6_94++stopd6_95))++((stopd6_96++stopd6_97)++(stopd6_98++stopd6_99)))++(((stopd6_100++stopd6_101)++(stopd6_102++stopd6_103))++((stopd6_104++stopd6_105)++(stopd6_106++stopd6_107))))++((((stopd6_108++stopd6_109)++(stopd6_110++stopd6_111))++((stopd6_112++stopd6_113)++(stopd6_114++stopd6_115)))++(((stopd6_116++stopd6_117)++(stopd6_118++stopd6_119))++((stopd6_120++stopd6_121)++(stopd6_122++stopd6_123)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA (LA stopl6_0 (LA stopl6_1 stopl6_2)) (LA (LA stopl6_3 stopl6_4) (LA stopl6_5 stopl6_6))) (LA (LA (LA stopl6_7 stopl6_8) (LA stopl6_9 stopl6_10)) (LA (LA stopl6_11 stopl6_12) (LA stopl6_13 stopl6_14)))) (LA (LA (LA (LA stopl6_15 stopl6_16) (LA stopl6_17 stopl6_18)) (LA (LA stopl6_19 stopl6_20) (LA stopl6_21 stopl6_22))) (LA (LA (LA stopl6_23 stopl6_24) (LA stopl6_25 stopl6_26)) (LA (LA stopl6_27 stopl6_28) (LA stopl6_29 stopl6_30))))) (LA (LA (LA (LA stopl6_31 (LA stopl6_32 stopl6_33)) (LA (LA stopl6_34 stopl6_35) (LA stopl6_36 stopl6_37))) (LA (LA (LA stopl6_38 stopl6_39) (LA stopl6_40 stopl6_41)) (LA (LA stopl6_42 stopl6_43) (LA stopl6_44 stopl6_45)))) (LA (LA (LA (LA stopl6_46 stopl6_47) (LA stopl6_48 stopl6_49)) (LA (LA stopl6_50 stopl6_51) (LA stopl6_52 stopl6_53))) (LA (LA (LA stopl6_54 stopl6_55) (LA stopl6_56 stopl6_57)) (LA (LA stopl6_58 stopl6_59) (LA stopl6_60 stopl6_61)))))) (LA (LA (LA (LA (LA stopl6_62 (LA stopl6_63 stopl6_64)) (LA (LA stopl6_65 stopl6_66) (LA stopl6_67 stopl6_68))) (LA (LA (LA stopl6_69 stopl6_70) (LA stopl6_71 stopl6_72)) (LA (LA stopl6_73 stopl6_74) (LA stopl6_75 stopl6_76)))) (LA (LA (LA (LA stopl6_77 stopl6_78) (LA stopl6_79 stopl6_80)) (LA (LA stopl6_81 stopl6_82) (LA stopl6_83 stopl6_84))) (LA (LA (LA stopl6_85 stopl6_86) (LA stopl6_87 stopl6_88)) (LA (LA stopl6_89 stopl6_90) (LA stopl6_91 stopl6_92))))) (LA (LA (LA (LA stopl6_93 (LA stopl6_94 stopl6_95)) (LA (LA stopl6_96 stopl6_97) (LA stopl6_98 stopl6_99))) (LA (LA (LA stopl6_100 stopl6_101) (LA stopl6_102 stopl6_103)) (LA (LA stopl6_104 stopl6_105) (LA stopl6_106 stopl6_107)))) (LA (LA (LA (LA stopl6_108 stopl6_109) (LA stopl6_110 stopl6_111)) (LA (LA stopl6_112 stopl6_113) (LA stopl6_114 stopl6_115))) (LA (LA (LA stopl6_116 stopl6_117) (LA stopl6_118 stopl6_119)) (LA (LA stopl6_120 stopl6_121) (LA stopl6_122 stopl6_123)))))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 40 [0x933038506853d8463eec037bd8c7f59a6f6918feb0449811e81665ec033b04bedb167c7ce66910d313c6268fe111efc021a40440e8d9a312c7f088f7e010d2fe911fbc1094a1f68c493fa21f4027e097f2c6e6f7]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 324 369 [0x38c4d3823bc62176094b408527a0822e63bf506b46f1107cb52d8d924406f661890352f63211c4a9a1fb02b305cde9534de208512684847399bd38b588062062a5a1aa4779106441a152f6a410325f5ec630be199f8e799e8f4332acf02fa0873f9114608830401c66b112a4673f4e2e68e38217d4ba3d828c90938e24e24e2,0xde0bb379ec12a2d8c378c712eed1056c92129c7710624204d3d89a1006847273c95192c3f9a19e7b8d060a0fe68678c7d1fcdcf0c76b3c0a20940bd8211472dc]) (by decide+kernel)
def stopd7_1:=stops 40 [0xd9e15643144ff103449f45c4bfc6608bb3fa8c7db9867f315db614af400b6a3f8cbf985dc52fbc11e2ff593b8460048ce49fac5dc6248118019f863b66f6a7a4098bd3f876a0033f0431b7dc4fe00f33ff49fcf0266f08c7dd8061a4cd8ffb]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 297 395 [0x9042a82f94af84aa9db5385aa7ea3a2b770f4eda21dd276d104910d272349e35639ce313a6a164a226d2be4aa22f510ae313a6a74da28471274db2c6213a684739824e218e203788688d04b39a1084e9a73431c49c9fd38b0a6f05d8ed19a9bc4a1b2272d78e28c4938802847148471237a712f4d0e630df318ee8f64a1f626f,0x245182203c6812668b68439ae810fb33f945f10fb25d0c710150b188238812501a91c0c509ac9364918a125191d33e13aa7ad8c45ea96b4421505c10552d6ba93d6c62077110321892fcd]) (by decide+kernel)
def stopd7_2:=stops 40 [0x998497cae7c40fb8b698fe6ea013f78704846ea093f8447bf009b10d2244048590621e15d47853fe2a87fb084bcd21f780c43cbf9247c7d897904fa111efc02ffb11fbcd2fe911fbc121641842078a6ff]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 321 408 [0xdb26da056d4629b725b56d024cd0ce90737fb18949648d12292462a940b3f40a6500e3b09152ba0790420c8c87126334af3c1a200c97411c12c6208e4c607221246b0aad7827192ae1e0d1de42fadaa03c9129190be233f243c918e07b143c940c85f5ad20f4e67e47d20fcfcf440db29aa848be82124cfc4181c5a3dc8785f,0x2538b9a9502d0b3343dc8484724ca80e3399af2add49caa6220408a2574204b1c90f4488787897b201f2e5b6810a6b1cb63bca2546291b64832]) (by decide+kernel)
def stopd7_3:=stops 40 [0xb30630f266070a0d0ae4183a647b08c7dd806f7b18feb34ded231fd609859831448a15811e818e8d82cdbda25cde544c923d8067609bd967cdcc74504953d8460067a09b6a663ec8de494cbe8067a51809be9652e1840ff5]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 379 449 [0xe6548e201d8c03ab82393ea9436bb883af801d4c03a581dc0743050a897c1d8c0ebe5eaa0e9e075b03a39dc6039f828d473f075703a9903a79b1682163692fcd00e9601d1c5bc66780e86073f07340e6e072f039181c7d20b570be7bd9d5e33d83958071b0a5039db3ff617839b9216480e66398ef072f0039580d5407274873,0x80ee60f555c561e0f2e0be0f261095bf30341e9ccfd20fcfc1dec0f1e91d81a01e0c67e0f167608f609e093fd83c3841e03c19216c8214f10d6a3df2da4fe718aeb503bf801dec00eee8cb741aead5ec1dbd188cfc1dcd188076f7304cf03076b2158472dc1dac812b83a580a51c40e8e07670963116e11a22822dc426cd4259,0x16fda4ed17b445a9e81efd6cf6220cd3982213cde90472dc37ac72d9cd2146694716bc0f07bb03db807b32077f03d782fcc63b8ea03c1eac00f4e07a308133f3b51580f3e0f01e6d1]) (by decide+kernel)
def stopd7_4:=stops 40 [0x1e95fc8dd72f6cda1fc23000267f613f820c75f6d97285fa095651a557048fe00b33f0cd5c8daa3f876a7e146bf898ae5ef16c3f8067e91808636fb89817f6c1d2b861f7dc590fe00f33ff49fc12ef3c59bbb25cbde2b87f08c7dd8066c61a6246024cb8ffb]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 291 496 [0x421c451c76c2aa31da063508e46b98208e32aa8c4489382ae73040811cc108b68e71881105b40995404a2e6454cea6540d2b2ab46a0bd848a53a298a89f86a2c8df69e0738e200a217d1248233f41ed0c711cca388a38902467ead88aa85c5a8538c9415595378cbb52685956a58d1b6a59edc89eb6de7abad056c0ed650b0ad,0xf69c408e606f56c1044399fa059502824e2da8967f048f609256daeaa15d8b3ad4cb7692aa0aa9ac5aceae9a89f34e72ef5d49dace5a815df0ae8adb256fa9ce330]) (by decide+kernel)
def stopd7_5:=stops 40 [0xe2264241be8dae157c05c57f42d5cbde3287f8cc11767f518619bcc576b8533d55d008fe32fe6177987dae14beaae8705fce8572f78c60f17facbb9549f6b83f57dc610fe11801233f14d5fc2d572f78be3ff24fdfdd62fe23ebd849ae5f71747f1895cbf]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 394 437 [0xcc569626a7063055c7740a7042f8783cf9066a810233c238967883c1e6d2c5335518807cb201e5dcc962ab866a2cf08e203c1f1c0f26729aa8ace389268d9f4105f08d7b047be84f18c96099f9ec7511f33f56e1cc5182203a749c48be2bb470de812e6d1c37a4ff62101c45825cc37a04b996cf51c72d81c104715ce6d1c37a,0x6dd089e085f416d19e2100ab6103e081b085f04085f400fbe07bb20be248b45aa85757840f81f6c0f6e417d686ab939f0f2d54aab4417da38ae9a76840d81f5c0f5e26be102e0bd52772fab8ad2c8d041e9c42a1b4238ee040b905f15d0217c1047103e9807ab7315c9cf85ea2cf511c0f05181e0f9e07a3038189af862a23b9,0x8508417addd45b4105610413858da27ad740ba2b1b4208d6f7]) (by decide+kernel)
def stopd7_6:=stops 40 [0x15788bbb2787f4c317bc40e14c751fc82622ef8e61fc90c5ef1112fb8e21fc033704bddf1c6e63a251049577c6f1fcc74027f8da3f9a4fca118e824fe111efc021a4047f908be5df1acff8d21f8a19a4c671fd00a1a77088013fd8869122de517f7ef041beff]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 287 524 [0xc4af189389638845b8258e242102235c25d58e4bbceadc44e920e83a1b4e3a11c56f05f3c872cea479c058d15085c16a13c3908e08a13c582c117824e0b108f440dbfa08906dc4ff44421028481b71bd684733eadc2299472fb6f1de7428db34182ba2110b6cd15c9b725d2df29c742fb77509e5e24c5fc1d165e28457f7412f,0x1682dd0b2dd46278c715ba00d381a124e060549ea325068e2e7880fbd71028c4f4e21069]) (by decide+kernel)
def stopd7_7:=stops 40 [0x2c88bbe3d8fe3125fc41e95df1e43f8460057f1302f704abe8d240824ff213ba000cdc5953b9a66e51480133b8463edc030d301166066a0a5c4463b9647708c00cdf630d31236728dddfce08632e26041c18886d910c38ddc39d3f08b88ff]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 296 523 [0xf07c46e9a21610e6406113613ede5b8bafc4f165e9c0cafedc638112e45b82088b04438087b0adeea08830d8b421ccea15718112674088f3b196f088b1ac670bdd7509e5e110e088320087f2fe3a097843786627ba5e10f62de10ee19e31b26ba0439b5dbdd03053ce38ade0437876dd9d2086b5bba0a312162e810d64a44fcf,0x48e5b87ece382c106dcf440a7a08e5b89d03e62d7310681118a113c221c94c785bc220c10e6764328457abf2f4f745ba2c22bd6f08e1785ba053fd021fc9e5f189148d04467c6e1ae8c704cfba22ddd08e0455812dc4e83a27c627509e9c56f05f386114e08a30a089]) (by decide+kernel)
def stopd7_8:=stops 40 [0xd0aaa120852a12a8fe12abb87497d00cfc12ef0a510df48953f15542415fc3a4827d009f823fcbf4b2eedb615847f34788bbe4187f30cde632f2bb88299e9ea8047e6177987dc414be9ea8705fc9d622ef9020f17fad1177c7f0fe90233f14d5dc2d622f78fa3ff288bf]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 398 526 [0x8535b74108a308084f57c22cc2b8ef8ad0fe09d427382044fbde2b8045981d6f5a11c56fcfbb188105d406ef844d81085f01096afba95c5687f28e21df7a12713dd0224c94a04f4274b78c56f175d08ab04478216d2a313c52389ee9472de274222d2220cb7dbce38edba08e5b89d10fddbce38e8318814f4e2192683a183f8b,0x6e811ce4d034235c04738238c8237c9b9682c236c0fe11c08e31470d821fc08df046da303c60fe090b8c0e211ae4e3a9e9c749b1811a64e0c60467822fc8232c7bc5d0461bd08bb208b7046382f10eb1de0611861460a08b72d74045f822ec2cf4116e01763128c7439c11bd6810aecf8ae0feec6200c5d19a6aba8c08a72100,0x49b824cc125e092b0124e48248c299a08e7b042dbb4247c048db5a0917048983a08f30121ed68242c120e090336ed0e047f999ce6c6ddbad6b88279b5611f6023dc0479813cdba11ded6ef8fe11d65]) (by decide+kernel)
def stopd7_9:=stops 40 [0x7bf008690a2025fdf1ee142217d2731fc39428577685e50fcd7b13d2fa015f850886fa2f2bd89e904fa013f2880875d1b843f8067e09779f8886fa90e8dbebfab1af61ea413e86dafe111efc021a5fd22de517f7ef04bf912852a3432e14abf]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 389 573 [0xd8265c1326098f04c58261cf2b424cc32cc246c1306097f04bd825dc2562174f612e60407096f083812d609671ef3b717fd6cc251c125e109630bf81c412be095b6b09572fe129e093b048f8090b1e8b9cd915fc8bac254c84250c1256f6303eb094f048d8245c120e0962784a5809476b09432093f6b093b20244c12060904f,0x1e33bf813961104f18795a13be09db04eb809d3466bd697f0fe84e7809cb08d7e604e1826dc04d9809ab3cad09c70135e09a72fe138e09bf100b430584dd8270c04df826ec11c0e23f84dbb5890b8c0e04d9809af4620308e73101356109a746242d3ce69c11795a1346d6133e025ac12be09377b1893cad0266c6ddf096704a,0x133302b38501904f99dc09ef067b0a2f27027fc24141e038515809fb076c289c070a23050d8287c05058410709f73b14627a41436059c309eb0b0a1705098283c1416041146206dc413d050380a0304ff8413f605c09f7047359ae362d1209f333876f05ac13c27bc13d61d6b5c4f0c0e209e7216908613ce8c40611ce621718,0x4291c14860a3f051d99c5851b9ee6bbe14660a]) (by decide+kernel)
def stopd7_10:=stops 40 [0x492df48cd821e41bace109f4021a4fca2025fc40f3afa42a15941218fe2de013f3d71ff627e910a204ba023fc5bc427d009fa4428812e8085a50ddc7f169109f4d2ff69101dbaef9163fc890fe00edd990e9f8a2905f72147efbe184036cff0a108bf]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 356 641 [0x2a6c14c610a970549816151e3de14f60a5f3a9450d0a8b054382a0c14fe0a7b0b0a771ac29cc05378288c2c29ac14b603a0a6705e14c60a5f052d80295c2450d5ac294c9c477f05eb41c420a4f09085182c5e7f5a04213c3df44421028481b70292d18363102ca39ac292d181c238bd4e7a1ea102460d05a0285c2482b7c5ed,0x58b82c4c058785ad0585828cc014660ae70160e4157e0b031ae15fe0ab7057dbd0a33020815ded6057ba302acc057987f02bbc015b60ac76b02bac2157e15815ce02abc15c602b7d6e056d82b5c6b25856982aac159e5e8fe1b4159607f4158e0ac30157e1fc2a9c15760ab7055982abc15560aa7055182a7c053f829ad18363,0x1f816f60b7720dd02dcc20b6f0c6b41605b5905b38101605b1802d7c080b5b3a02c0b5701686101536107f02c4c05a981059f82cac9057187f0b3b0fe21c2c9c0587920b4f03f859b82d2c0591bd0b0b05a382d0c167e0b3b059b82ccc1636d350b2f054d802a6c059582c9c16460b1f016160b1b69a8]) (by decide+kernel)
def stopd7_11:=stops 40 [0x33f05e1b78d8a14dafe412bb8ff905f55a43f8067e08936f08f40fb5fd1105f4b443f8066e097bbe38dcc7450494bb8463ef4033630d31237d28c7ee826fb698818599098ff518c3cdf7e31f3757def66fb999ed22020ffd]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 410 726 [0xb05c98301c180602ffc905e5841605fd8417ee1e36a3bf8b0bf305f782fac17ce0be305ef82f6c17ae0bd305e782f2c085d182e0c16fe0b77016ce742f1c17861d4177e0bbb532d4185db8581766114cb416175e78e20bab05d382e8c185cf905cd82e5c2429c90585c982e3c1d157d42e2c05c3802e0d1818b0fc2dfc16ce9,0x50b8b05f596d4316c2c315c18a60c1705f38313d250c4b05f184311c1a743f0c1305ef8a2aeab381f80b0c33060782f6c17a60bc305dd82ecc18860c3f06175e7d1b655f5cf527da2ec2eac170e176e16e60b6b52ac861d830dc2c2ffc17f60bd705e5951adb97818668c0c2f018560c2702c308c183e0c1b060b8304c181e0c,0x9309dc322c2101a24d0c8f0ec321c9136af61c60707f04162071b60649b98647a3102d2388978cf60645b58643a3101a0320c29094627c6063f914680863d87700baf063b9156885d8c7112e06398108b351cc1022ed18e20c3b017e68c0e323f10c370603831bc17de0c31ac848319c18c66704bde0b0307c18060c5f070559,0x32ec196e0cb306538327c0186578328c1936032ec9076f181c1fc32dc090b8cf61966358657841956033d8470329c0651a312176e208e064f80c9b20325cb98206222d0c]) (by decide+kernel)
def stopd7_12:=stops 40 [0xa13035d01b6ddc231f6e01bbec63f9cd37748d9ca3777f38218c757182f63198107053b874b7500cfc10c6df7105ed3f803ccfc6fd3d27f3c09b7b24f6019b94602f8c18b4ee00e3039d3f1575dc2dc82faad61fc02667e20e417dc8d7f]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 369 815 [0x3bcd3c7502b8db36a5e843525fc3da0ed1d03c60fe205c6070289444534da2b8db20a1fd02c38a4995335a11c0e0966d4d26a5fe426310184739898a4dbcd905a6085c9ac5fd48aca5ad4a17196e222ed56a56c0a25228a3102ca39ce4e60b08e07148c70a54239cc520bcb1bac56bc6278206b3b40a5b14947398a3056b406f,0x6cbc5c750a542df188c15ab0be5bc5a9e2acb22dc09a4aa76a9a18c4e31d057537dc921cba1b72a11c9d64ab758c965ccd0d61b4ed54e76e5c8d17fd76eb25194bf8074ee16ebb35b559611aacbc54ce42abfa68bcdf5d8ac99508382699b194d9e8d657a6dd4d076759ed4a7ba4eb1976e66a2665465dcade76e01ce388dca4,0x942872626e8aca7791b534f255610d0f18eac1db3ae]) (by decide+kernel)
def stopd7_13:=stops 40 [0x3028109daf76c4142fd04dea8d169a2b790225547f00cdd230a3025d80ad302bd777e7a09213ba000cdc5953b9a66e514801301b6ddc231f6e01869851808b30335052d3b89eb75005981da874afc033748c28c0978440ff7]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 349 872 [0x233e0fe120a5205a5bc923f900d8cd724034641fcda60fffab29071665ed165146386c132f6efad4fed465b06e58d52e57b514e277d30f86394b65faac81c90e2c64f287f15922a2bf0e7a9922859cedc2388e685ae69e0b4391363102ca39ac4385a2c1c89a3970b913678b24c8d05c8ee0c8ee179ab74c59a9a60b1935c89a,0xb4da69fcd44da92b5396ab0d769c166d553549a055287e17eb445a1e42f93702a8199cd2113ebd43ca52cfd0eeeb5534f52ab351e692ec42102c4245507f62d9465936fb2c8b1fcdd9650fe4d148f6ca46e8b853b53b59b2847346382c0fca69914d094d34c846a70d54d558b05a2cd1488db241b64cfc8e96ac6096630816c6,0x9e6a953f355d546bf0f6577ae6543d54d27dac54ef6c6c9532355756b58d5c15f1523db62]) (by decide+kernel)
def stopd7_14:=stops 40 [0x465fcc2ef30fb20297d0a90e08c62bf93a905ddba41e21c0aff5882ee6f21fc23002467e29abb85aaf61c6417d5730fe118019fa428dbdd726046b3f09f28c6cb08143eeed105a2bf944fe312808a09700cfc7a482eeafa1fc230033f0973022050fef]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 436 943 [0xb359dace5b0c580522a158a858fe1b10b903a144a4d2bbe2853e5890b4758bd862c64de150742a24c29ba35e685a78cb121d628d7104f0edc9bb2c871632487e719d5436e0fe238d39869c36981404a6e7591459ec10408a781b9d645110420508078aa8a56a948f571b186e6571d7a54a66b15232df4575ba55d1a98b24589a,0x82245389e3fc1af2a9e6d413181d6b4e0707f092c9a51cd60fe9c2cda8914e27f0a8ad4d25845b7871a8b5b40a2532a14256d4d10b2692d216a427c94ea90dbcb12169cc34d0d69579ab70431a90375849b295444b6668845089e2c36292d3a8b481a4144a651242d35ac2f38ff1eb52bb6a453445e88d055c7f122689b354b6,0x20d4f568fe9c0f183fa70b36a1ad08e6b07f8c40691cf628c1a15e55439a57d3f6896e68857183fa1fd388e8688079a04f1fce9545a36448936303a1fd02e303a1ff59259b4969c43ff32d1a0]) (by decide+kernel)
def stopd7_15:=stops 40 [0x2447ef0424e90ca324c3f8467e09778e38deda093a21953244bf8460067e91808736f279425d408346825283ed4c8f43c7462f3fdd0e129447cfa2e2bf9a3905de18c3fc6608bb3fa8c7db9867efbb98cfef2bb20299ebc20152c1db00bf]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 370 971 [0xaceb43e5f6ba2e8fe0ae5d1adfa9caa4cb4340296b5284d1fd5b6b35b9a90a5700f4a31215c414aa1cea5bb445b14368fe9c5bda334ab7ebcea4cb5162da75a96b6bea1b54a3f8ab6d5bda2cf354bed1622b571fddf9a75bf5eb5265a8b16e1ed2d9a0ffbe341574a5a94adcd562174415ba0a84d1084ca3524e554e166d247f,0x6adc44ed5a4e5177828be7e6f02a12a164a5f5ec630bf3251b60950b458c524c7d0bdb112b79760a558a46d9bf766cdb4f3f9117e45e4f68572e2f2e2bed5425bdb181c1fce60b25882383f828e6206a562b94f7505ddb2490510840b1446a8c4b836c541fd3c1577fbd5319d08b668857df9a95a12c6e7d416a947f4ad345b5,0xc73ccf1da2d868cf17761bce7198ec34b5d2703e62569263be344b7be35580bb16]) (by decide+kernel)
def stopd7_16:=stops 40 [0xd5468bf85c852a7722541974fc55509053264ff1c1d29f422004fd22de517f7ef0412a992e012b0ce8d16caff69102164848313e17708cfc104ab6f86742d94fe12b09bbe4a8e406a904ab447f00cfc10e6ded17f0952ff4ee3864d3e8440024ebf]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 322 998 [0xfe33ca37582f94693a95a8735536ac4e41bcc4a303ab39469c8340e982ac59d3b00eb5e49433c5b410f720c82c524abb7c8ae41379f3724fbcd0eb3d4f25310dca66d5cc64827a564c65b86d5b60d52ab45bbb14a6fab04769e7e2566f6d9038b0f72ac8bc7b40b6e655fc41a17f0b74ac98c9b75248bb7399c710c712b41a8c,0x195cb451917f0388f6e3b4cae5a2e96303a56165675b794d5c8938b98261248eb36dce73189ab14ba6d052ac148a5d9b75e6b402914f4728470d8ac4ca0c14954a54ec5a2055c9e852bcd5f34dd6ace69b2081d3d62d4974be52554dc76a]) (by decide+kernel)
def stopd7_17:=stops 40 [0x3f7842a37e93425546871c9a37dafed3fd861afe246bdb17afea13e8460057e39236f279425b41eb425d5fdf7c20d7f7df1331fed0215b7bfdbbfc30d8246d17db61ca17eb40d547f0439b7b40b9464ea64d97f08c00cfc10e6de4ba14aff]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 313 1036 [0x8c2b6737884b9d886f8436c21ae33d021a696219e10cb1d3344f61e78863876813b10861842fc21264217610b71bfa668847ad8859842bcdf042ac214e10a32b1b96a3abb0fc427c213656212e109308479da17b6211610872b1083083f8e75b6e1a2aab16ed21110ed5a0dc883d95a10770edbb9cd106f082d8413c207e941c,0x688a1844fc2276113708998428c213e112f0895b5d4449c2246111f088d9d887f843ac086f810b3256086d9dc42bc95886ba3edf47ff10d3088b94b421565718222614b10a708878442c220e110307ff10cf270438c218610bb0213e76ac43fcac4432d1f10a3087d810f70885f842dcac426c21e610ef0875876ac439c36c43,0xbc44bc233e0c0e233ef62296d75119b08cb8411c2326118f3b118b08c384f4e65a1b1183731029e08bfbd88a38449c22fe0d5f6e22f6d15aec45dc1d08b98116f08b589622ce10a303e7d3375d08b18457c22b69622ae10cb086199cf61f4cd11233b768454c229e043e3e21763788a58451c83a66888f9d888d85ddaca9bfa6,0xffe21c60de089593e9589]) (by decide+kernel)
def stopd7_18:=stops 40 [0x32857f6c12638354fbea4887e266095fc9f1fd245160d0115fbf3c4cc136f2bb1c80db5fdefc22078afef7e013a21a42881969691020a0a1640914749090627c41914388990923e458b437f4359268b12ff]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 262 1128 [0xdabff6287bb1414b4e009b95a0137316534dffab14b32476a5aa5754beaee99d45ffb8aca69bb08e27aa969c4c5ffe3135558db4d3f69c125929f4c1d3d881b0cf7181c5d4a69fb794d754d97688d6dffd6867b8c0f19ac349c1727a16c7d388986bb4e24e202fff3550f997af455573cfb5dc880b2d0d67ff97a87a9aa69bb9,0x245b1269f908e2b37a05229ab94fd04df157eae60882102089e6504b154acf7d0a02166b6e5b429406fcad5653055a69ab4036c47ff2037e9b5670df3b0a8d2baf7151701373]) (by decide+kernel)
def stopd7_19:=stops 40 [0x24b481229090e2264241068b1a10d25fc233f7e7820835de3a1a51d10d2065a204181aabf9018fdfb8d687f08c00cfd23010e6de4f284b683d684babfbef84186aa7f744ee1aac74406cfe906ab6f744021aac6c35a38354ff7]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 298 1055 [0xaec253eb7126b087d95896d84b5c0969bd56258612a35b8873bdf12cf00158aac32da15a12b7094d84a0c24ce9044b2c258e1025861029dcb44afc812b3093f8498d22576112b7095995894b849ec24be12af095584a9c204a8c2051d129f0894d812975b892da44a4c251e128b06c4a1c202db96f9dba1283093f849ec24ae9,0x7b84b4d6efea1bab12f3096995a4031f48dc60b12ef096f904704bac9078c750a03b317f03883d40825d6f6305a96733c76a38e0be60a7896bbd10949849ddeab55ab11253095784a3c24e67fe0896584aad6e9f123b0969844b3c258e56254e128b0937916e22265ce6d58f0ed8c111720d897385897184b7c0250e4e095f84,0x4c9c264610a32b769f0146c4c7cac4c6c262e13132b11cf60cd8f898795897d907f25a2616117578fb5d898393884c0d26a0bc7cde25fe0466209e4b7588d897d840a7ab425e612d7087fa3d09]) (by decide+kernel)
def stopd7_20:=stops 40 [0x31d3f9244cfa019f825def8e33d8467e089e5b7b81a65590eca94fe013f2880896d329c3f821cdbc9e496d3f2691fc021a4fca10f5824652a134a7f1eb04ade119f821cdbc7ac9751f985a2c3afeb0a87fabbe519fe383f53ebdf8440f15fc027efbe517f04106df]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 243 1226 [0xd74d57a9472424263250a0d923b02c1aac7df769f4bdf67ddb65dbfef8155829db160a2b22a154ae592a609423923272a493412b40a5582249aa4112b16493424904cd4916db8b9824cc555a013b04562e978a009b89068a0d821701bf08ab0f75611c01bf42a80df87fe0ac854128c572c59b74fc8854ad3b74f916de8b20ac,0x20ad0de225d4646a40acd5823b110876ae34ad27109b009bc0acb76abf50815ab255c6414b350b351328ce2ec]) (by decide+kernel)
def stopd7_21:=stops 40 [0x431b7dc417b41c14fe015ffc50219166f08c00cfd23011c6dee839d831e719fbf7b7fc22d84fa38e1f6f70711139c468c0ce23f8460067e91809336f0e12fe9871c3ef6e0e4b742350fe118019f9a6025de48e37b08f44e740fb1cff]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 236 1251 [0xbb405f5db1f4a55afd53d8240db44572ab4e8ca8582d1526cc119e33da10d779f9f19aeec4e3432ed279e8156ed9c0e3ae5bb5de7a08d76900cfb3d089ab9563bb704a305c572ed1d4b68b6addbcf04b636ccf4cd0ce90737867a04b70b681568434484b41dd085605128853525476a5d5c8c7d0bdb66256e81b5d8814ab10db,0x5ba04d0291439dabfc8c890ba80b414ab484b5580b5add0a6880b57f5d542258f62d145dc6da22b955a4cfd668]) (by decide+kernel)
def stopd7_22:=stops 40 [0x7090fe118019f822cdbc52c726578cad0fe019fa46026de58245bb914a080a7efde156391c1c5b68e0e3f84ea076a0229d0067e146804bbdd5a6ee2623911142c787f00cfd230136f7509bb86b9fe3a72fae0e1bd47050fe118019f9a1c30fef]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 268 1037 [0x7398a098503c28164adc5616d0a038427e65693b2dc128c140309ff81563b108e7313fb616d7713ef016a89f195dd6d8f89f58bd44f7cac4fed91344f9cecc544f6c27a6f2da27ee13f323351d13ef09f584f9c09878588e58dd505423827c613df09ed9d1989eb87b46fb6e86a3a90d521d113d32bf79968e86e55ba1d9351b,0x438ce69c0e3102ad382886141f0a19850bcac50ec285656281614430287e14375b8a138508d6e27ee4287e568478d18228761437081317088ef8750a1999bb102626111db0eba285e142b0a13855faec747520508c5b8ab1762826b7111d72e608a07804423a6b70488f141b0a0390a018507c8505cad09ff8506c282e371084,0x8a278da144b27059b29516adce695a8b48511cad0472dcf]) (by decide+kernel)
def stopd7_23:=stops 40 [0x304fd8176c0ff6077b303051d9618276c0a76063b6f50db4230033fe8c34a0451b7853a7f50bf41065b378067e9180ad36f0af44e95fdfbe80e47070f1a387816ea484fe015fa00438fb7e598cb10fe08505b7a17a4358e470b7f]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 227 1300 [0xfe3d066ad35f4404dccd076ab17fe0989deabbcd5498a647b5da4ec4dfc150fe32dd0ae55705564a56d52cb964a2428dfa562cae6a56d52ad2698ac743fe5b972a2ca86a4ed15821d10ae532dc9f4a568ac76dc563aa55a9428935691957fad49ab751e6821d569a3ad0448ba2adfd102ae7322995988b566d4ab5232cd589b0,0x94d376e5956926ef0a9a62b9769e9936356416ec4d6d4070de80e193edc0ebd2097b5fd5daa3592dbb4ceb5281b6eb52d68df0]) (by decide+kernel)
def stopd7_24:=stops 40 [0xe14cf488d08649fbe7c2303c4033fa8861777fb987f8e14be91182190fe68233f788702bf8a7a565dcaa53fbebc2303c5b78048c5e11800a31d7228c7411a519fba09f28c74b0a37711f4fe126519f436db7bebc2303c5b7800438faf]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 390 1032 [0x8447dc3a267642ad6052cd6e2a9e11f708559c2ac614af06c0f8847cd6e5be76e8557c2ab614af2154b08f9bae6c68b620555c2aa6126f0aa78552c21ff8aa384534c09798123f0bbc68b64d9178f7fe2a3615430a9f8546c29fe153b776d3bb68a8d90a2184fec2a6e15334fe2a5e152b0a938533c8158a918547c3ff6c9b28,0x214c72b48530c08958b120700abf814bf0225de12035b82e609af6881791de363d02af615770ab995c78aa3a3c1b06ab43ff10266e402ace1277778d4856a3c55bc2ac612733ff5ef8a5d8047fcd8b55865b42b4852ec2ad6155f0aab847fdc7350a3c52dc204ccc847ec0267e4852dc2ab6155308fd840ab7bc768a59840997,0x5b300ad7856ac0a10569caca382a3615930ac78562c27a090d8561c2b0642b46562b3e159b2b159721517022562c485d182b2615132bb7cf890981730563c2a1e05c483c7b15e9dc3d5a771080f568562c2a16137b15f120b35ad8c548b5582b0e14eb33041581c120662b061110a83adc105582afe13470ac532c226e604ad0,0xac58549c57c488c2b4e6a1a3a07d1ed560ac38548c206a5aac121090f8560c2a3e1]) (by decide+kernel)
def stopd7_25:=stops 40 [0x65d87e821bd7f7ef0da3f844009f822535bd26c38b8fe110027e08d456fcb9196e3f8b8ade85a391c5438987f60398f070c6b1b171b036c233f60391c1c31a85c63fbf78888e4cb50d200a7f7dbd467efb730cfdf77319fde0038fbb]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 339 610 [0xdb00ad1855cc29fe138b2102bce15e30aef84e2c5b8aed8054ec2ac42159b0bb15d70a30573c2876958acb855a762ba615cf08a9b81048cc22b5e1018adb8572c2b8e562b6e42b569015c30adf958adb8564c2a6615bb0e99f122f2b0f3a5a0adb90a12add158f0a97817122b48ea770f569dc107ab4810152b0ee5b12274ab0,0x66afe6c586c222779a42278b0b80e6ba1704ec18d4e1e0d491c4188f16a19c63b0cf26a221688a30441a7401c6078cd715f306e2104d195a0b6857bcac7680e0902bd65621ddb8240b09857fc2bf6157b0aa187dd02c1e160b0b038568c2bee16030aff857dc2aee153f23df7158afd857dc2bee15f3478af7857ac0acf8b715,0x1e84713bac0ffa85c5414d1967bcd3d382d5bc4879a4227c78b178da16172704162b0b0d85d40228956c16d162f0b15938e8b13816230b0f8449]) (by decide+kernel)
def stopd7_26:=stops 40 [0x136f7509bbcec8beb8e87f08c00cfc11c6045ade16f917d5930fe118019f824cdbc41f22fb98a1fc033f04f9b7943e44faf7e1103c57f009fe61a660a5a44085902451d242449b211371b46900d1c650e2264cbf4cbd21137cff]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 272 1420 [0x1df94d0288db3cb689558db3cc6915ddb94c670013de5e6b5c73c239cc0dfe5340aad0796d12bb4124a71466bdbc781b5786bc5c04dca3e323c8f1d452b2553f880889ff9470da64c63a20381cafdd275a1494eba94a1c501c7a5d8143bb2890f20c88408cc373cd029e07028ceb038f4bb1171044f47c452edda1737fcbb4e2,0x1d03cf095d8085822cba1208255160e8ca03a074086c8028451054a9dc05dc2f6c44a655626280356176608c68fa15da1311ef3779f2992e33a01872e6bd1cf4c63473]) (by decide+kernel)
def stopd7_27:=stops 40 [0x22fce1c7f111c8b7e6687f7d7846078b6f00cbc2ed81fecc0c147658609db029d818f91999620569b7857a274aff4322dee421fd002c87dbf3243f8460067e08b643edf98e1fc136f2c122ddc4053f0abc8b7b8f8fe13a808a74019f851a011ef7592d1f775957f]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 235 1450 [0x23c749fe33e76a08e34a88ffc25dafd367519552695d6079e97602169019f4bb46fff89b2ecde24d196432a2286aa2c3e84d03b2083351631c9105aa2e83a7beb58bb186c581f5551657e2c42c435fa12ddd00bac12b97584820c5441d485076a20e8eca10451062a22b700299453a812a15098ece71836f22ea1310840881b7,0x85428f4c6386504c4208e7d0d18c671ad45c01370a3e498f]) (by decide+kernel)
def stopd7_28:=stops 40 [0x3f6c130b30630f066173a3c0c2b2c085478186cd83de8f033463c0c142c0e5808f608335f15946840e9fc41c9b19d18306c34df4135d0cb62060c61e0cc781822583a6815960d9b1a283050b03953eaa6400c20ff9]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 272 1477 [0x17f33e7b0aa6ec44878824017f4824dd821f1f91b2c929bb96701ab271f94cfd5480bfa54a63ecd55325002fe26311bc01ab0157b1017dc8017709bc06ad188947349a522e54b284a6552c159f4f6d170bc59f5dd1644e5d0275f8c8fdca29317978fc24422e465d4a22f2e83f012f0bcba7d06c5432e4a0905a4c0c975209a,0x8572ca92e144ce00bf9655a5401ab3b9554e4553d59e3eec06ad23ed8567dca53594c017f0cfb251202fe49c4c11202fe249240f1005dd29a683d0ec25262cab1f0f43b149211f]) (by decide+kernel)
def stopd7_29:=stops 40 [0x3c0cd188628f03050b03951d141b21cd894ac2ed6251b21c589d6dec1066be2b28d1520bb513ac327f0db5ec223dd804d88691221440974048591d20c43c5ec231f76019b1869890fdc00c50fdb]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 379 1510 [0x1e4315e018ab2005fc314e0628d188627c3136189708189308c478017f0c459020c4380620c30fe08e0c3d805fc308e17eb217c72021b243086183f0c3b861cc30de430d613b8bf385f0d2900bb90c338618c2ff68c0f005dc2fee017f678c2f8616c21e30ae105fcc2f9e1853338780a599f3c613c2fae771f0606c02fe91da,0x1a6192300bf80647c032360180707a710322e10f040c89840643c1e32161907338c4d863e1e87621903031fe005fd1f18fb0c7b8017f0c5d818f3078876031de18eb20418e707c600bf8638c08637c31b618d70c698633c0a043c05fc2316e18a30c4b8620c311e18cb02f5e18c73b18c30c5f862ec316e10c3f90c59805fc31,0xb1839603cc43100c43ce587b408195f678cad85286ce050619577b828ca98653c21017708652c328e1002ee4ce2cf01ab3b119e00d5863e7b4bd887697b043286018fb3e789d89ec431be1dd0327e017f2190b08c6d8774320e18fb031ae18cf0c9d864dc0c61862fc31566719330c9795c627c3116064ac324e7708e2063dc3,0x660c32fe04052c049e197b339ec01ab0cbb85f7c32e6196f338127865ad9eec5f6c9c40cb3b3c40c]) (by decide+kernel)
def stopd7_30:=stops 40 [0x13ad7b088f7e010d2025485da13ac3fbeec237b7dd8066c67460c1b0d31237b28c7ed826065b2d3103050585990983182a6c3ccf81985ce8f03044b074d1e061596042a3c0c366c1ef54fb]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 323 1633 [0xa291aca1233c06ac62b45da661b59559c093c03567719ec96269a193d92d4b3a0c00a0cc6a01418126a47d89a6933da68e68014b139e97b49960d005dc9939e73acb12b5a4a602eee754b3e4498ce2273c9127d9202ee014b294d340296400d592f69340296004f00356e60127bbd73d9e3f20356f5524013c480a5897093982,0x9c0d21e6902103170471065408013d251c772444848a21a1f60ee9c54aa71c8d0cb149c705ddc7d30411583cd6bbb4e2d62186b91ab9abfa92d388595b54654b6a95d405dc8ca46a5ea99286a02ee6d579587503406fe77529afa9eaa100bb930aa498e7a6a92a54a662a2aab0ac880a5863eb2a0356024f29cf006ac8]) (by decide+kernel)
def stopd7_31:=stops 40 [0x1cad11fc033f28c0419af842a345fc394a0d3ba499fe1a727d0db5edeec22078af6f76013627441834348910a204ba0240cb4b488105050b2048a3a484831054d0f27c487344a542ed44a3487154fb]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 499 1701 [0x4a325c624c9cf030e490e6007386314bcf030c402834b01e680a0c7b8c4c49939e24d2e72c3045141273f2549746bc8724f300b6d2d1220a02db1ed0212696781c82f2492e798060e935fda5cc47b0368e00a593960145a310b802ee4ccf94c9624c004f002960401ab0877cc0a8c98009e0052c0b80356e6840bad9e8328e73,0x900177002b697957d50d2608009e52c149cf03b590393d872a880052cc6a00bb94800a5891e680c6c67a933c1245c014b12c192433c96290491473520720a02cf215d6580a5a5262e0127900a58013c00d5b98049e9cf33c9014b12801ab1289f689124052d19cc1260a0013c0296cf172152d50f629d80356528052dcd239ec,0xea910c533bb994051cce6f42dbbbe4513d3e06a676a56737b175c86afa61a206467742343a7d39294b234b349d6abd27ba3ae5325d9f9b204cb49a6c62004f002ee273c346ea292a31c10086c88d59154ce900bbacb854c960bc968bc529504014b139e4b021b0259f22021b3960a62a21aa60029694d6558d4]) (by decide+kernel)
def stopd7_32:=stops 40 [0x74186c12368dede3450afa08335f68862859d2fe118019f946020cd7cb9d056502151a2fe8621429dc9cd09557f742f2c3f30a15f6d8309e8509f3e8447bf0086901072a66784051fed22042c908bb820e56be80a5fed310065ee1ca2b2ff]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 314 1785 [0x7010598aa6915434439a50df694b4bf402ce125d9064d72074b5c133fb8c0cf613d6109650a10694b7bfa3da4ed484391214103bf18cd4a98028e0df2a304cac55ed514436483ac0eed9c474769bb68a1b428d69310ac43b1036f22040e6df24eb11b04c9a6b424f43a31c58548fb5316b38877cd20692c16997f27b4bdabda9,0x125c99e00cf8f6066b8267972e780d59d9bc06acec182c7e534cb25ace050f8e54ba6a52d7696343fb29b25b35296c8a6ec02a7c4d7216cd1045d92c4082d16ed4a1a22ceee2d296a67378b91296850d84a9f0caed8a8f60517842b39bdd3da0a1f554d4fa95dc60]) (by decide+kernel)
def stopd7_33:=stops 40 [0xb2424189f133551ce5334c2151a2e54ffb1869b7bf3c1066be11282b210a82e52fe11800333f08941d35fc2146cd37b92aff9a2bd871afae5a8b368fcd2ef1ef04b3c32cca07bc2251fc23002bf0c51af973a044a0e9a0acafe3de3bda041b5f1c70cff]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 301 1518 [0x213e0cc7812040bf429f358e8cc5a521c931ffc728c0cc3a4727c392e1c9b090e4b97b9105f88e498723c3916113783306901bf20719c032fe9562ee38c619cde38be568721c5fcbd78e2d98068819f9da4fa438ae60da9f1c830e3f871eced6d6838de08e2b1c770e39837a1c5336ed5632f69671c6b47c713ced09f1bdf7b9,0x17f70e6f8736c9f1ccf0e6bbff8ccf85fcc039a613e3b1cbb24fa01ccf039964f89bcffe398e1cc309bc72fc0391e1cbb04710fb17ef0333617eb21072cc026e0665c2fce4ceee395e7fe5fcb11cab0e5bb3e3e05f8e4390e5397ff08e0e3b853e9c77d8bf181258227cf69dd70439661caf27c72ac394e403ac664d2025e481,0xe02c378de381ce321b78c0e28cd7ffd09f1ccb0e77921038e7584739c28c66086c738dae304d704f46f043346]) (by decide+kernel)
def stopd7_34:=stops 40 [0x699f946020cd7cb9c2251fbf785fafe48eb786c864fa3a6013f35d04843a60906ba9fc74c12af8467467e51808335f1d315947e7febf992a3fb8e4afeb3e7d86149f5efc22fef7e017fd8b7f45fdfbcd2fe911fbc12065a5a440828210aff]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 343 1852 [0x1dcd555a9586fb4fd8c6c67b906319b9a9ec46ba4cbf4d128411d55a0d0a2f59a9ccd409a74b55168aa3417dd1f8026e48db95340a592e1444a7e310a7ff4c37cc64bff023553ffd30de66a94624c97ffe404574a7d2fff189b14026f397ff842b2d3e98c735afff1829f5ffd3f2262a2f468a7cffe9c13729f529f4dd040e1b,0x7ff9e6d3d9ace35315b7abcac7adf4d12fc3c9a48cd344f9e4d3d1acd3534d3878b449c4081520108d4bf91569dc8939aa43b655b36a225045d9e0d655a78b462965101e4d72e1415c6a160a26fd2c8ae348a9f10b0592bbd28269cc285fcabc9a77b55a6a4202fd310aea9e54ee69e2d034cbf4d8c680a79389455cd41d3ada,0x1e565d59cf668b3cd569f8295f42a7d9cdf2557efb3ed528ad3e076e774590e2a922cb3ad1d5664d]) (by decide+kernel)
def stopd7_35:=stops 40 [0x3253a66d87f04322cbef9f00c0471af873a7e11682ae9fdf3e01809332f9a6de0bc34f1b1429b57c8243266c873f0ffb1869b7bf3c1126be1667f8644be98883dd0fef9408b9dafa4fa66b864fe010d27e910a204ba020895fdf785f87f0018224fbf]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 340 1896 [0x80e20de9c496168edf813b9ab1350ecf60ef58778c3be64e22be17f1823bbe1dd30200ad8771def00b30d15882fcbf96fea23b9ecf8fa0072c3bd6af97fce6c772ccc5edabe72fc779c3b8e11b63bc60bf665b4ea8770c2b14034e763bbe1ddb0ee58771c3bae1dd30ee78772c3b8e1dc3080e592bf7c4ef6ebebe0edda45de4,0x7763c663d8f17878ac11c378f13a310ee8dec735d8a580f0d8788c086f1e1f24f82235a8c4fa576e6ba1e1f01c4339c5627c0e96b8201e1b02738ac4f81d388258eff8785c8412c77ed18ec783c3c261e0b0908f039d83c061df70f0780e218f058781c002782f99fc8b4f6092e7a8780c28c1101e340877fc3bf61df70a3198,0x731020b41ac43c8e1e434621e3f4621dc078dc3c668d3b1e3b01db903c762fc378318cef869ed0814587743c6e06704d]) (by decide+kernel)
def stopd7_36:=stops 40 [0xa35f7e7bfbc10c6bf7083604703203a66f87f00cfcb0a9b7732942e94fdf7c8b57f6330cafb818c9d33743f846003ccfc6fd1f7fd27f34dbdf9e09b7da62061651e84ddd9065ecf7c344569fc033f28c05f16f8618b44a77f]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 337 1938 [0xcf58ed7aee4074c0896b4d1ad3b5bef0353779a76a27cfe6b20db2a215115acb962d945fd3e2a7c901c30a5ed689adf76da9c164aecb507cb58b6a745e2cb4cbf94d8b45f699ed836a9478341305315e2b13e074b5e50329a669027c48388d749895a7c0eb5c9522df945dac5b53d120144a21eb49f5ff5c860b528588d78cb7,0x49e35b36a7b5a4a7d2fe0ba9bd4d419accb527dd6744513c059c83b59a6cfb669a58b4059c07913cd71002ce75386b5ed4f1243c63a28c42102128690a17f2855218917e8427d036a6cd0325084fa06d4d9a064a7c424d9a0b945f80693e849c44889f35e40d346881058213e204ae5426eb2c22c14855dd072a8035926c974a,0x7457f94c]) (by decide+kernel)
def stopd7_37:=stops 40 [0x1a4a14fe51808505afa1790629f470343aa67087f0db6be119fbe7dfbe019f946022cd7c3353f820916be45282029fbf7855afe53ab784ea076a3f7cfba00d7c28d3f826bf69881d33b8067e5180a135f0d72fe118019fec61a3061890fef]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 314 1574 [0x35fe4a3109f06bec087cbc6b1b66835ee040f958bf06305b7681c06bcd2847ccc00a387cfc3e760de3e6e4e4a1f230f99816710ef9c8f9787caca4bf031f2717e3e463da1dc6f4c00a38430de379e43e3e1e8b0f8d93e06a606f2c3b1f1b0d7784746dc7c0d2d0f7b84d8f7f86b9d20f7d9d5f3b65a36e8f8b81968dbbce457f,0xb40fb9851af196f962041628c40fb78400a38960b0051c3ed61f670f7587a4c3ec61f5f21f5b0088687d220aa11f570fa787becce2c0051c0ce1c8b0014748b43ea61e8f123e964f83846763e9e1f4b0843907d1c3e861f0727c1f47028c4366d06c2c087d0c28c746d1a0d838103e0e0518e8dab41b030207c1c23adab41176,0x1028d7008630e8df58688c8bf43ef61f7727cbf0c163eee96811b45f8]) (by decide+kernel)
def stopd7_38:=stops 40 [0x51d9618276c0a76063b5f50d7436dafbe7dfbe119f878b5f7cfbf7c033f7e7946be12e09a7d84fe09433e946020cb65f00cfca3015a63ef857afe9d2afbf7d05fca0432dee062eb4ce50909fd00067e2ca9fcd33f28a400831f5fce37f]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 309 1957 [0xae1fb70fc987c9c3d4e02a9a8d34160fab847c9d1853b4307ecd1887ebc3f561fa70f51840fd19d1f9f1bed46da063f361f9721f930f51967a995b475658d381a0fc79084f9c2d471a063f16041f870e58d2ada6b8fc180cab6a3ad1020b10207dfc8bf43ef62a1a71347c8d18e952d38da5fe9a83bce50ee9a873765d4e2752,0x401e0802c3f9e5d5426707feea32d5c5b3fb2cdf4801c9f440061fff0ffd9dd2aaeabff5c9a026ef48e68827fe6eb57368fe5811d8ffb87fcc88f68a1fef0ff587f9c3fc6563fbe1fdb0fe38487f5c909ff6ba347f4c3f9e1fcb0fe3b35575687e03f86299a183eae1faf0fc787e2c87e6c9f43f7e1eab03f2e4f8fc987eec3e,0x3e260813c40961f0727fd4f8f87b58f5f87c6c06a6204725adda3790219355d91ed1fcb0f8587aec7aa8abcaa4035176b28d203f07e2ded7fe3e061eb703fa6426705230d655be901d880dc5f9019880bc2013717e101593f06a7a46b59c101371b8d5c1affc04dc404e20237be403e201b100b87bfc3d661efb0feb8804c]) (by decide+kernel)
def stopd7_39:=stops 40 [0xa7a3fbd60c8e061b547430fe11801233f14d5fc2d4bdf461a6bef9fe4d7df3e11ad7dfae13ed7dfaeb033339cafbe7c235f7cf8028d7f92046a7e13e8feeb17f38941894fc7a53ff461a609fb02ed81fec0ef3020d80fdf]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 331 2068 [0x4dd225217e60344c37c952d1d795b23ff22a15261bccb694cd4f1b44a25acca85fc60f42d0a2702d506bc8d426a8a311d134545a084f50518e9d1b4549a0934354d5af50d81f35f44d0382d516bc6d5286b5aa2101c4378da909f15168240817e2b13e6b05aa4d791a93d57b795a21362c810acbb0c5534c52ef2575c2ac8ebb,0xd022727044e9e8d1ed5ab03468daf935440df69fcbcd13b19ee4bf629facbcd01cb02b4643598a18d03ad72548a7f27e35096b40d875b2db55889051856a2907042bad7b9a84411a026e8c579af7b5277415affd0471df6f8341258227cf69dd70426a5202b2a894ca80a4540567552eb3a9951975a6b6acaa2552b6b20ad200,0x17ec5335107a3576ad581ad1b40e4bf6299acbc]) (by decide+kernel)
def stopd7_40:=stops 40 [0xb9b3f0d908cf582088a7f8cc11767efb7a8cfdf6e619fcc65e676295ebe7c00467f197fa88fee617f989ef60467efbfc17f63157c9d432381883533ac3f80e8cfc7c51cc57f87747df11b4fe3060031f3fce90d195a7f34115f8678ff]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 479 2097 [0xf1961a03d612b3eda9f03ad70841c8840c29f907f8fb6a7d9a6c36d961aac4107d80bf1589f038220f71b6d555a11c441e60559acdb4441e640c621da15554f8bb20ef0338d965a2aaa965a41be55daaaa883acac34149f4820eb027cd720e7107199d688837c5fa20db1dad0835c8565a194d0bf2d9a77352b4d7b5aa440396,0xa7b5192d518422e6152d5a2a0d7a5a080bff2b1a8839dabac6aa2d65da0706a422620f717e42acaa67c053c081751d0d1eb5aa934661af535430df79f18358cf6cea0c633eb9a7b11ae8ea6a54da92d4842c812d4bfd9512b1a421e01eb247d353f18ccb61a6a7f2bb52d4bf95da41f60eb6827d546bd8d13f18909d3d90858b,0x7e71b47a66a94d635aca35e6687c2ad05ff67c2c571d4848c84290c96354b6ab82dad9a8470bf4e74ed0a3f0e8801770ee938bab6ab185f802ee1dc5183d43428ec6f2d9b4dd2afa908fadd7254a26950d0147237a96851b92d6baa6358e6b2ad7a1a1f0bb417ed1f97e422e2fc399a3d5b54e6b2cd5ea211b468211323d369a,0x90ab8442364f5442a61385a82fd0a2b4429da8cd211728a90978847c5ab528ed78da908555535410759486bc8d2caaea5034a66a04044e268f4ad525a326d795aa14686429ec552fc848c4296214710a1884fd5eb8aa42460a47256d0cb95213b109ba7d51099b1d4848c4226c2aca90978a1694ed133e029e4884ac424e7559,0x12d525510858e068a2364a9aa0c9340c96]) (by decide+kernel)
def stopd7_41:=stops 40 [0x6624947f04d7cf119b773d9109ffb27f488cd3f8447bf0086901087a1678cf11fc54d0f23e2ee0843daf96797f3cbdc4386faf7fd97fcc9fd210f4fe111efc021a4042ee99de33b43f825be21c37d7bfecbfe64fe90bba05c50d1cbfb00c10fbf]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 316 2133 [0xdc5a07593e9b25df1de7bae414f18e216050a1b3b0b6b05b388a6dd90ca6c5cbae54a2112cd30e410c80a3804f600a3a423885823685c6481eda04009e90416c4394bda4e1143f60db05dddb5188239ccde9c401ce8c37db22c820b621ca5ed0a31484715b01a30256e310220876b3b60769ee4544bf1940db1e82a859da7964,0x1389f8a4960512b7c0ddc16e60b633b7645d0fa25743c85b78048a0775462162e8077e1dd5c2d7d29303b7d01b19d85ad82386c05a23465672650e410c80a3a311eeca220b04d81fd17184503925bd00b39734227a7058847a206]) (by decide+kernel)
def stopd7_42:=stops 40 [0x3aaa3a9a3a8a3a7a065a5a4408282859212fefde317f3cb7fc42cf2a4b5a8d151a2d5a0c8a265ffc23f7924cf54cf347c5fc630f526de5463fc4386faf7fd97f7bfcd490dce9fc924636f5a71f621c37dcc492bf]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 317 2162 [0x950e06c69769c56e310ccb61a198ecf4394032ec7685cb72ec63897f0b7f0a5275486fb14a5507aac2a2394db7c0fd43d7d27e1ff97d14c41914269a3ac89c62197ff2df8c1194ddbff94d4f3a7fe8a4c0da710809b9bf29c4fc2dec1b03ba05bb84cabfa1be05670442cb4df10d0a7e1fd7c91024fa4886c263064068c2037e,0x5246f5002a9595134dd8c724a8dcb7d30744e503cb7c0db9442e303c1511ac89edf406c60b5b3b4d98925f2a5fc3d16f8afedf08e074d0cc169a697f22d1465be203866ff3eb5fc3fa4bb912871698a7eb7c38c88408cc373cd029feb7c90e259194]) (by decide+kernel)
def stopd7_43:=stops 40 [0x1fdc57d7f32d4f7d9c33d14217dcf71fd02505251220242c8310f2264f0848b3004fc5247fd88693f48808bfa04b05259f8263e318795fe608967a2925ff630d33f04b7c43857b9bb21efc22fef7e013a21aa4ff]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 464 2224 [0x8722750068d2009bbd90b830e0ae6a9b9426009e176727b76a03460d849211ce2d7d8b2c5972ab55c1504fd2627f56a94dfad913fb154df9bf1a25013721424908e296be0c63314c068c949212129f9efa290551540da7045c04ddee9534e4a08c8adbfec144c4291132f5335a554b5138c432ffd36fc62529b5abb38e2529bb,0x2e037e947a84d928101a3080dfbd29566982a453f01a3212a140da710809b8e388580d18da053044881b668f490068d211c936211c56c068c08e388e392810cc4cbed164068c1212092a9f920a57280d19084d00d191229f8a244253f194e27f2fd9529c4fccbe59438ea0346cb54655325909d71574d53fd15498950a2ee50b,0xb245232029e0527e875577d3a8209acd7b417f9f1617160b8f00a7901c94fc4421d544209a21a24529ffbe86702ccd35f8fc253f263f02e2c4c350daa8fd55184f34a4695ff448433052880d18ad453f0954122b14068c5aa29fa6cc914a2]) (by decide+kernel)
def stopd7_44:=stops 40 [0x4c2cc18c3cc4ccf0c24e18efd7ee867b7d4ed6ba182c4ab70c20f20a10e0f9f412164848313e2264248f88396c5a967e098f9c6b1f6e2bec18c3ccfccb587eacec533de8c183eccfc72d3f826be83b2bf1071af7]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 402 2176 [0x8053d1a33e8eae922182e8c8887c8aaea243f121dada4486e04886cea4a8486642118d93f259865b518485e4fc2e7c225023a9bc242b08909ca3f02e6c4846231727e483a8ea29a8785fd7c904c47ee08e120f888ac2241b120188c9d281120d9be482e240f1203823ff3ff23f33b232320b333385c99d8ccf8482e8d022500b,0xd68c1168a393fc105b66193fd2471060923187749c4ae51c448be2453121588c9c4466234120f8916c4456420346222f048be245b122b8913c4886243b1219890bc2e484e0bab3ff2323462b1d53fbfff5122b93f020f4620889ccc310bf33e2c58122984489e0912c080a7874911c118f93f0888ccc5750f0bfcf8b0b9b05d3,0x97e24bb27e892dd5f092cc495eaf9255824a704946408124f8926c492e24731249abe9c5647e8415ab4e57c4923c027656009dabe49160921c1241891fc48f62477123988fec86b1f884558c73d1d246b048ce246f08cff18229ff8843e85d37e028e040589233842028e4e0b7403bf095c2d7c3b892358016b3a8919c844202,0x49ce24e357c53f575a3424df124b891cc37e49b624d7093faf92698933c49960931c126189fe4]) (by decide+kernel)
def stopd7_45:=stops 40 [0x23001e67efbfe93f9a6defcf04dbed31030b28f426eec842f6d18fa7f05f1af8c9885f73ec3f821916be81a9f5f3e01809332f9a6de0bc34f1b110afe7c87fd8c34dbdf9e08935f44217d5af0fe09f2af8460067461a67a91be9460210e0fdd]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 418 2300 [0x8c23debf1849c62517049be0449864ffdf10ce1686248357e3f093fc49ee251309f92878927c1249f624f312858f7c936c499e092fc496602507124d95e56d0078c167e247f656d4fc4fc0940c83f093fc49f603f003bc491e2487059d891ec2baf927b893cc49de24eb126b8932c497624af11ff98d6be3b56166e2477658d9,0xd7f0bb312a59deb0952c62a862c3592a39d84a8e8c424244a868cb6129f80c11261ad925fa3094ec497645b0c56bd24b701825ba4cd206fa0d129b92cf094cc12598112978963b3d092bc064a4e252b21725233b5e928f8949c1291859c246317c215004f6eaefa99f866ba251f242148124ab01820baf2449ce0251b28fc092,0x5b37c5c932c177601c3121d9357d5646b4996a7f2b692c58961c4ace25630be56d67c5f559792ed25830690bbb5095fc4af6257727e24ae6256f12ab9d12cfdea84ad6256720f9b1bf5d64ac61743ee0aba9e04abe255b0df0955c498e03199e5130d41be804fc8261a1d12a98953c25626f807042176e01d300e9890dc9ea37,0x259f12c5845c954c7b6ea28dab259b12c3895ad6d2254f0372ae92cdf4934c177e01d3121f92d46dd3f9534967c4b36ca9ab4a9e4ae60957c499e044b2e0d8b258312b785fc964c4b1e25]) (by decide+kernel)
def stopd7_46:=stops 40 [0xfdf417f2815bc97c42faebe1213fa000cfc5953f9a67e514801083ebed2b3a7f04282d7ca7d7f38f10bee7f87f7cf8051650284d7c35d3f8460067fb1869891b7946befcf7f78218d7ee260108d1fbafe65285d29f916abe83e217dcfd7f]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 366 2265 [0x57505f58970d184b7e24db05f39384b760be32123cf0afe17be5fdd25b712d98935c17b60bc30fadf10910d36ebfe0ad07512d7896ad82b42f5c123588f2d6e9be17a6745d05e79d23c72792d382f2c48ce3602ce25a3002ce493c135dd016705e3845dd90e844201437d00b422040537d00b5e8840b48437d08342058a137d2,0x12b782cdcec303ce820bdf43333e6b804319d1170b2f0181674cf92ed9be4bae764bb606950da412eba30340880da164ba6256b064b9e10972c0603811225a733c624028e1649be014706018959c17fe161436256312e39be06ee0bfb05b19dba4b8e0bf7080b5a89eea25af05f99b563cd92d18405ac4b560bef225a726f5e5,0x97dc4af61061583fe0825f33a02c97bc897ac4af60309c0b1a82d955d4844080a6fa01612f3a30344aee10219550b422e165e0308ce99f0505a199c307cec667d3f25e30183605dd6895cc2167e0c173a225df6b0b3b0182675]) (by decide+kernel)
def stopd7_47:=stops 40 [0x3060041f3f692a53f9a08cfde2fe29e8fef597f0fd10beb438a829abf85aa7be8c34514e8c34c13f605db03fd81decc0c147658609db029d818e218d8b15afbe7c235f7cf8004d7ec0841628247f28c04196d7ccbd3e82b4c0af10df]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 331 779 [0xa4ca6f4993c9f9273ac06a264b37c5d0c4c8e26437be4c7e263b131b896ac4b0e25a71309898cc4c5e17262b4bff2627462b1d53fbfff4988cdf0987c4c362617127188fccec8e2c4c266f92378d81787260f1eab18c1764c1617571303913019da70981c4c0625ff4627e4b06925ef37c97ac4bf625e73b25eb04afe0908e0b,0x1efa5a6f886893fc0b26b3127d89abc89aac49ee09a9c4d4624f3134f9dfa4d3626973b24ef132595931189a4c4d1e268b127589a1cec9a0c4b269164cfe25b7133d899ddeb7c99ccec5be4b66258f12e3a326c93379ddbab64cd6764cce3d094acaedd3b26632b236f7a2eae25af12c585e50cc983c244cbe265b27e4caeb01,0x3f250b2175b223972b09a9c210208b2c805936589acc4d4605d7c4d8ea29a9f91c98233f022748b1c225de17b2fc5d7c259a25a0ba840e4d8626af134f826bf2b175b4935d88cec116184b7c0bad93f26b70a0875c22a96935589a6c0cd27e4bbe00e4b762597021253b1297a9f6a25070bad93f21d7121b07438df250333821,0x131f89b3c21111589b3c37d111593f126cb13618049adc85d1cad]) (by decide+kernel)
def stopd7_48:=stops 40 [0xa2024ef476b1a063fba4ef4ee0a1e51da468087f60c17357e202259e90d8447ec0bfc6608bb3fa8c7db9867f319799d8a10cf4b1c5f8008c7e32ff511fdcc2ff313dec08cfdf7f8213aafe45e217d68e2d3f80e8cfc7c51d757f7df11b10ff]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 509 1496 [0x29e4070985c9f888411d58422cf0868995c4dc60126d7256132b825c337c94dc1373ac4680f593f23472b4f814995c9f803d69405447365762b4b11a0ba08726e30df09b7cac0b62b49b6c88d0c24054fc9b5c12df8494cc9fa21eb3306f880e08407ac0a53f21eb04da623f7047104a260943c2404c7e6f920f800a898fca4,0x89fd80d1045ce40435637c6131589c4c12e581129f863f19ec169387826f727e117181d21a7042d60f0bfaf820513859131389c1c4e06026ff0137d812f49bdc9f937793f4116f845e893798564dde2623128b911d988b6ca3104c3e1081045ae402c584da61130d913758053c93f411d7b9d3a822d3335ed05fe7c5df0db0da,0xc9cac226f31325849c9c4a36234b009181856913778991c4e3e2713209c1c45fe234131f8990c45ee1138188bed184c7610227e67c41179998682fc5939190b4e131b89c7c225432271b00a792749c5c137f93f08bbccc216f0785fe7fdf25d308bb05b5fb4053d1a33e435e7444c6642108e137d93f08bac21a4e13178973d1,0x74103a713a80e024ebe04d70f09ae8ad62e8473bf1d68420e4ebe1709d6de80793ad840295e3420b3c43c997c93f44eae275304626230b47a26f313a589cbc4cae265b04e9e230702461e4ac994c13a58272b0125192f7af84c9e3d08c2ccc9d1c4e86273f139d89cdc7b84e66272f2b1d]) (by decide+kernel)
def stopd7_49:=stops 40 [0x7594fe95651c1f37804349f9440441e8eae34347f60808c08d67e13e518e96146ee23e1ba8d0b288fe118176afc1145de1ba14e8d094d070480cd40a34fe08636f08b40e14fe98e33d825de48e37b08f44e740fb40c73fde120dd447cfa510131aa2da8d057f]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 158 2520 [0x1060b53f0566134d8137923861b55cab28e7330da62355c6074ac0398ad94ac315a3cd0849e2b448eb1292095be312b7c6256f7440258c0fdbcb72d212887ede938295bc238058c9245d8470ca9cb79f1c2280e782388b7cac724639291c2f80db82f8814ade08f40b1929c4d08]) (by decide+kernel)
def stopd7_50:=stops 40 [0x1647419e8d205a0c43889916ed091fe19e297d76d1a2609da313f844009fbf7945fc25cef0c1048d0b1a2dc860a125816474bfbf78c5fcf060aded2dba1c44cbff847ef249a223fc304a36f16345b94d0f70ff]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 334 2339 [0xf01d6b84ff644fee101cb13f995c689fbc0827eb00e59593f389f8c00e589f3c841d13cd81425606d227df080b0e21b09f6c2ac9f5c4fa627cf16f27cb020384f8e27c32b0dc613df827bb20427b7460746d591a196ac9ecc89ebc216d04f565604f4e027a313cf89e6c11c2797464b489e4d2c526c52c53f5651c4ad15f4e2b,0xd39e941f80e8481569cf448d684a0fce887283b140d8a04c89f9c08a0dc1407913eb809eec89e8c0a56141d8a0dc501627f313f589f8c250660a0bc24fc64d8b4a0ac504e28234b026f0500e40ac4503e1281b004de27ff12d59401bd026f02b281714098a03c5016280713ff8a00c4fa627c313d589e7c03960569ad6b3127f,0x241e5bf28670ae32be3310029e35c607910029e1594239143189f3c9c743808bd7d58200f98a17c8128433ba285b093cd90ab285720a14c509e284b0a30a11c5086447ea]) (by decide+kernel)
def stopd7_51:=stops 40 [0x8636fb882f6e1347406fd3d27f34abcf026dec9c2f7a361fc030d1c67e116e134643f8061a4ccfc3857f10770bee8b87f34cbc1786de3628536e134543f8067efaf34cfd2301126de11e81f6bfa270bebad8fef3e113a21a4fca10678245bd7f]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 301 2586 [0x12b62b90fc68ac0fd6ab11fcd956810daafc60ab506a25632d7fa4290aa815ca18e1fad44ea2ff9621442b52aff095fe7eb54b0aa9ab421afab120d6ffa698957f8a2faab3f428be0911a052c3e5aad5f951955a95cacd4d43e9b5f3dc85631de411f4d13a56299adcb253e5a0ac94d54aea56a6458d08564a633041581c128c,0x3fe803615665920ac12b0835752b13657e30d90aa81581fed90572837180503f9aac04a7fb5592a500078fe68958902a0a588d8abaf88bdb0572c915a579e257c40acfe68150db12c3a96f3d3115a99ea3]) (by decide+kernel)
def stopd7_52:=stops 40 [0x1a67e91b7f26046b3f09f28c6cb1c2f7289628d1c99447f09708e0f9fbb887f08c00ce8c34cfc25db785db03bd5f8228dbdb2870df492c81257a344d6408dfd1fc030d1667e19abf89eb85f74843f8053a34cfc28dc268f87f00cfdf5e695f8c48e0fef]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 300 2614 [0x450445b0515cd7d5a22db2928f2bb4d21ed928eecaaebf342ba54d34d24d5cb1af6a21560b4b60abb113748987e01444dc47abfaa5aa95612ae44b182337281e30a5502ad38ee55c889b86ca6ab01a73b40da054ac59b129acdc3a82f5a608fd456f8c5635f15a95695eb0538acaf9ff50aa2b764ff8200d047aa5bdbd3a7fc9,0x128e340ca85685d2935f102a166d454aad57d989b27563d396bf226e754042c9cb29e14af88debeccacea95fcbb7d7e46ca332b5f86d0aabf226ee16a5728af80f7810560704a32bf6aa95a698150ab9154894020c60701155f451aa504a9856a54854f4ca8455aed8b6ab415a20d728958]) (by decide+kernel)
def stopd7_53:=stops 40 [0x4348097f943a2bda088d271fc027e51011caa3b98fe72a713d8447bf00bfec47ef34bfa447ef04bfca1255ed2ccfeff46ec7f009f823fca1cb2efa4a348c7f6091907c51e2120467e16abd871b85f4d8c3f84600514e8e0fbf]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 388 2367 [0xd14c58946c511651e14c38a4ac4a2e05c4685ab95880944c0ad3852de292f146f8a32c516628ab1285921298300e58a21c51061c5685a989e3c8a5fcadc56cb297714bd87dd5a29731ea956852d052ee055c2add614b98a5ac51b628a72b403961407048aff39b1287f141da3c0a53cabe2527e452c6715a506e40ae51b8c4ac,0x4329a70ee8575ed14e18108a6fc14d18579651c29bb6b0a6dcae11c97ad070a67c9c299b215c1d695f594d9847a194cb9678b301a714d7bd04253267608013f047114d78518cc4188d748a6ac14d38a68c2299f14cd8514cb8a64c31c411c4216f2dc1095bc6204afd2341023a5694c7811ad388156e9096b046ba297b1499bd,0xbda29ff2704388a7ec20a7aca31014fb8a79c08a7cc53de29eb023310b994f39206dc482dc4829e30094ef95d2bc66bd629cd70a78c1cca77c6784735d3853564e14ed92bc5729d714e9829cf08cca72c538e0]) (by decide+kernel)
def stopd7_54:=stops 40 [0x13d5dc3b51f8066e9180a13779c9d4033f0431b7dc4fe00f33ff49fcf0266f08c7dd8061a6026f769881859908e3730b74f6019da46025f728b3e3e73009fa440472e9a5a3f9cb9c4f6697fb48813c577d2b1a527f7df0f63f844003a2bf]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 280 2683 [0x6a5a1095118bd381951d8a8dc1519b99ec11517938545602a1308119e18e648e20a89d188a87c7bc2a1b462b8274a88c8a87d9e5e542e04543602a1705426160541e18e067bd5d3b188a83c9c10bc1082389392b5a0e211505848428c16af33fad02109fe888420509036e9082dc41e87a8412812bd1503812a030a00a5d221a,0x31c0c5738e202a5f015178477572a5b4628f952b81152f927654a6454b60a95c8a94c54564e2041c146152782388a93c1d3891c70a89c84a8bc2ca92c548e2a43314428c0233205951987d951f801c72e]) (by decide+kernel)
def stopd7_55:=stops 40 [0x1057ccf4a65087c023f8cbf985dc52fbc17f2755dde2ff593b8460048ce49fac5dc6253f1e94ee118019f853b042412fb7ca10eee9a629a5e409dd51fc033748c0569815e9213b8061a66e51480133b8463edc030d30137714b2cf8ff3]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 293 2693 [0x8e2b9ad20431238e22a5f4a465f5388aa3c217a3552a8b063b81d9c8eaee316b12a8f05e8f50b954584069c6eb850aa1cece381ab861b00d2381c6153b8a9cc54762a37015418467d5c7630a9fc5466042267d5e30a9ecae73235aca9dc20ae6ca9cc95fda41ce389495378a9ac8578620a99c1f1022f01531842066d4809e82,0x238aeb1c431c112b886bd0056c24e15598aabc555602a6715538454862aa30154f95ca9fc0815ce601118239ac0003c54c62a3f0cc01f315f8288bd55caa6c154b95954995cd828034323358c40815fd96f4e2b953d84d54d84712057f651cd60938863831895c43411cb79ac024b20]) (by decide+kernel)
def stopd7_56:=stops 40 [0x7f5825f7f9137977b24bde9d8fe732013fd391fcd27e508e64127f088f7e010d2022a54d373fe9a87ec6e6934cc7f637249ec22004ff621a448b7945fdfbc10f9a3bc85c301715fcd1d3bc6608bb3fa8c30cde632f1bb7de807c28fbf]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 318 798 [0x6c7a21dbb1f744bdbb1156b8ab4c0e8b2f4edd05d95678f684763f2cab2c27798ed388638938558e2ac302420aaacf1c0d5c15e558e2a4b094675acccf95038aa9c053ae5756d6b6310a2aa32b8862121702a6f46096c9e9aae9c29d3638d2ac315358a91c57c2a030954f84539e1155f82abb2b572ab71233ad4aeadad6cc62,0xe815818376ea3d92c10c63855fe0f72e4b0434055fed797421084202afb3ab1c779d73113a157b81d074369c76314b0de055e618c12acb0655de774811ecabac08a3d8b05827611ce623d37fa082ae7244bf41045cc76a5873455b62ad70559ef658e895698f4ab2c0ebb8ae1571b9855be74ab]) (by decide+kernel)
def stopd7_57:=stops 40 [0x3fb41126142a047a07da059895afba8e1fcc33798aeff0a67b0fa011f985de61f7f852fb0fa1c17f3a1fcbdea283c5feb7e5df50c3fa408cfc2d7f2f7a823ff24fd67e5df4fc7f1894fc8dff2f7a7a1fc23007e57e0970d1a4b5048fe118019dec61a312fc90feb]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 334 2753 [0x9dc76314bcfba0e9473980945afba877255820ea8c5cdd425b2a0f63a7314b175d22b170a8f6211cf6e829c745cc3d2a0961ba71ce71f96ea76240813ba3e9c4e8826f08e7304de9c41cc11e9bd389d104de3a811378a3108406f0f8b1e12c377ca11a815d172e410439bb41144200c6389d10ddd3a9c9e64ba51c96938e81f3,0x1021f678c71d860b9e59e0150a0873f10854b156480822b23e20c46b8204956999f18a438c135c37a4e07196e11cd78c779c124b9f7500cba31d4ee1e1888a2d7c774a55ba84e711ef0538]) (by decide+kernel)
def stopd7_58:=stops 40 [0x3ef4037dd8c7f69a6fa918fed04df65126f250a84c2811e81f69106816682482adf4223df80434bfa447ef048590612241548810445a290fe1ff630d126de50a8166891fc231f7a01beec63fb4d1fd12b2490fed]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 454 2759 [0x91e031d864390c03747699f87b58ad2c07b1bdd21a2040835ec5887086720095c7b44b4cd2b6210e6ba10308e235d67f2c10036e07734b4e4b45f04f683076f6b89380bae4009e0087c15a38ad0c0ee20456567e1060ba64010f97b2b3b20156566e12f8043e4e4c61599b3c2b2f010f8e3924bcf258ac2f820f3f4010f810cf,0x9315c78ae2c570e00a4c085f33f10696ba0ae0c009e0adfc5f33f33e325cadec56ee0c106f1c41ed12d6381f3045ed083b7b5c06dc8020707b9a3100278adcc56de1dcadad185f0f6f064980cad9c09019160415b18451340ad7c17c4056b64056ae670a36a008dc17c0a4685f39819accfd19f94ad3b5abfb746695a98ad3c1,0xc0ae7c5f2bcf15e590036e2bb715c9a5e7e900db8af1d9e15e18115d980ae3c808dc0036e07734bcf0e5a417c08dc82f95cd836701b702e4be7a01b76795df8ae9c572e2b8b15bd8764b95dd8359e82b8715bb904b8bb0aedc5766cfccf2baf015d5841a02ba702125a71097c5cae8c573e063008dc57362b970220417c4d72b,0x12c01b715ef8af6d185f2bd70832bd30eea580db83f6a5]) (by decide+kernel)
def stopd7_59:=stops 40 [0xf8bb9c4944166c97bd4f1fc36d7d7bd0881e2bebde804e88697d48b6945f5fb412065a5a440828285902451d2424189f135350b25352d105522050f8d1e0d0c4535250b4521fd1e04be924410fbd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 618 2808 [0xe301939e6b92e8eb298a49482b2c4939804ae4184704d725d239a8c2f92193ecd725c12698cf05235245c9759f817d12f29c499225f3dc6245f44cba5ed4a6ce497c9004f12e67e1a24013c497d389a632e6bc81a4c10be6788f6875c974024a35c9711249220633cb245f99ae4bfb44b39820523381a97cf3da0081c21210cb,0xae85d02fa97c196c011b93525f010c23e25b50be7303105cf67e0cf25f24013c02e7b3f4c335c974989a69e7ee5d2a69a3882a92a9eaceb23b6d50349a60a0013c5f0295cfe33d8631c48eabeab3f764ba0bf251c135c978cf6a325a0d2667e4a0649e720819f61947104b491c418fb8c4c4999f893159fcf32586865cd74804,0xb78e0611c9d74f5189e067b005d30497ccfc3466a0a4155758c42863890a25820174dc5f2c81038942c29a5020713a98a9fa832ea17c9cf2502eb804cfccf4c102eba0b252b503954d58c913735110924e38a53045f77a55034988004f13a824ac81c9ed02ee6ba19749ad494c12f818a8470bea325d498a9228e72e40e4f609,0x203864b28e730434027e275e310027e00e441]) (by decide+kernel)
def stopd7_60:=stops 40 [0xcb4401f68f8a01f6311e447f77f45c527fb1869b7bf3c1126be50a84c21f69fc223df804348097f9418ebd84780e109967f7fa1e63f8447bf00bfec47ef34bfa447ef041669aa20afc7fb48810b24220b318f7]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 445 2913 [0x3601ab803578ae7b450522249564426191601dfc18ae28039c083b29ec24571007390827592ae125096846c5acda0e08665ba5703d695f5804bea2a61bfd4d0c8703bd83d629cb281c338e0690204f900e7214adc6493180eee0c411c4098724922935c039dcd08386c032bf13d2bf59efb49c90c013f1af23ae5045b7848bda,0x5a9a3883114cd2f1a8412cbd684a660556052ed97ad33e44a7a194ad41bfd14cd2f5a218c196a310cdb935d16d214432e5c893301fb16c39328ee8039dec5d82251943f611c428badff6c18fcec192d8608dfe228c11069d047399bda388340a7a913148031fa303e71a097267c9ec0d12d9b699e1eee3d81886684de070411c,0x108236c1d119ff5730441081044f052ea91460880e9c49c29]) (by decide+kernel)
def stopd7_61:=stops 40 [0x4dbe5142b7b4134fe019fa4513082247cdef7e117f7bf009d10d2fe511f7c12065a20418bf9c5ef55c823f555354c7f0b549411ebdadf87fd8c34dbdf9e08935f285426108f41a4e7408b3fbf75c73fbfd3210e8868ff0fb04df]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 350 1251 [0x513e1484221a9657260b91c12d15c7911f0b90c5c7e0cae2c242570e2b2b5ff96823825c768f84705fb1b611c2e371719bd0411731da0d85c6ef63058eb85bcb7471c17cc14f4085c66f6305f38d04b2e2f19e5c563d82d12c9ddc67a06d3d82ce7198ec0e0a30b88c9c0f40556045971386d85c46101cf0b87c85fd2e1b5ff9,0x425d1edfe31f8c2e7f173182e8b17438ba0c228c11069d173f832e7b11f2e77248e065ce60440aac939bfd05cbe0b9bc5cd609c0dbb034077f97278b92c3c062e6717318b96c5c9e23e9638eaf6172f9d4172d84bd96fd90bcbd7971d96ff18f899cb0cb95c47cb94c84e719a1d609b0d1bfd9c963337f868b93c2811068b92c,0x574e0f7440a3c2ed46171d8b83c0917518ae8cbfd020ae7c57365fe5d3e76bfcb82c572e2e6708220d0c7973f8ba6c5d2e0ba4c9173f8e7]) (by decide+kernel)
def stopd7_62:=stops 40 [0x35846af8fe45282029fbf7855924d5d1fc27503b53f0a324b7ead8120d74d591fe727d00cfc10c6df7103a53f8463eec037bd8c7f59a6f6918feb0471816e9ec231f7601bdec63facd37b48a7f5ca04dec3dd39ca18a248c2fb]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 383 2794 [0xbb1c1e5d7e2f0705e0641977f877432c0bb4c1ee977d845dee2ef321965d7637fc85dde0f44b2eeb17738badcae5d4e9bfe1771874bb7c5d660d9d0785db6017bff6cbb5c5da603cbb3c1765aff97578345d8ebff9e5d562e4f3b0bb0c2175f8baec5d6e2eb33a25d5e2eab009f8039c2a3004fd32e82d7f0e9bfcba9c29102,0x23c4bc3d2e58039e2f3b05e6eb68bccc00bb84028f0831296039e0fd80e38bcbc5e56101774600e791793b3e30bc5d2c2f2302404f60420073c5e26979e1fb027b0167845e3e10039e04185d9ecf48073d9e05db62f1b06b3cb96daf1701ab5ff0bc5c5e260013c22d831cc9710223c10bb0d188019308bc3c8bc2daf0665dae,0x231062001ce18e240b3d9c70b25c8e385926431c2c8f24591628e2124e1643927121296732c83005a640821732c7f252c4104e608b64c58f612c70b1dc182004fc11c2c77068b63c58d6016b003ee45cbe2e1f096c58b19cbf979f8024722f3f0b886dba5b0e2c6300b381e1c04ae1235e8021b212]) (by decide+kernel)
def stopd7_63:=stops 40 [0x1a28dbf92046a7e096f09f4585ddf5e11b7bebc0304fd8176c0ff6077b3032c36f0a76084926d6e82058a18d1b78460067fd1869b7853b0424937b081048509fc1065b1fbe8124d650909fd00067e2ca9bcd2af400891f6fd637f]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 335 2855 [0xef4109663804dcccbb1c2ee5cc607d12cc33ff2e230597e0bd5c0cc32f530bcb1d965db3cb9bcec4067d197fc4b9aceeff8fa81e2d5eaed3885165b85dc60a0ff8470b6ac059660d202da7165793818b32f432ba13dba5e9e45b462f4b4ab8e88b67d28e6ae51cf617a395c638805c3016cd825a2f432bbb105bf16cba452c5d,0x97c38bb4c3b0be0c17bf916738bdcc1e59c612cdf080bb0b36c17ab832f7b17b7a341e3b2f7722cd717af8b6fc59a62f3f00bb76204be2f5b166782f7317b7b3c43b0d17b58bd9c83eff865c862e1317b18bd696dd9d55d8226bc3efffa048e025f17af8bd6c3b66082e3f7a0bbabbe95a0f1eab5041da2b544c0c02ee3d05cc,0x16c09bc089651c6619681801ef218e167f90cc767a182e790c70b3ec88d4b39967b8016f28f2f6b467a1967982f8b2ff2fab17d3917d18be2cbd12cef2ff1da2f9f05f16665f362ed717cb8bd9c5f263d0cbe3c59d645f16661]) (by decide+kernel)
def stopd7_64:=stops 40 [0x2a7088fdfbd81242a71fdfbc444926b48fe109fd463edcc33f98cbc499dc42a360f967efbd14cfc4155ebe7c00467f510c125dda0f95fdff4527fd81197f04de68232f789bcd0467ef17f14f4acbb87ea7f7d7846de01232fd6724ef]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 577 2881 [0xf030bab57dd4becc863885ff2cbecc17a38bc8c5dce219a0a7e40556369a5b8611d683cd8184d5ebf2a5f665fe25f8e2fc347ed8cb4a40befcbfcbd5ccc64072c0ba02ab5b04228e4872d17a98bb7c810b9cc5c4e103cba4dd5022707b0793011b841c8810484beec25f6e8f2fb33391123e25f5e5fe31c0c910ee080440db12,0x6201d0a2f2f177b9d2d2b17ffb8d4bfec5fee07a7030f97f88455ad4afaa97f985fe17bf8bcac5de611d45ceeaf96ff8d7696e58412fef22feb17f38b4ad56a5fc62fdf17ed9597eb97fa07a3030db85405e317e9851c6aad272585f564223cbeac5f565fe8bc9c5dde2fcf17e58215a0a8e2e47170b8365a5b8e1fa6f84d079,0x12e8357cb80c95cd4696e99d04c0bc8c0ac604e2d4753a98118c07c603656602e5fe0f5e06236da80bd63013337737555a08e24e18078771022dcf1c7105a76960ccbe2cbfd5e0b5e5cfef6588c00c17f98b4dc2601611dd18038108a385a660e317f85f0e2efb739682e7b67c40f562d2f1bea029e0f61801900f38bfc2f830,0x9eed5560bde570c172ddf1a4d2ddb3a5aa6014f0470c0fc08412d4f003b651883121746bc772f970ea2e875b01fb234da5bae422d4b51abb84712128c6619825877473802b64600617f97c98304716ef8304301979b8bc0c607e05c5d2d47181db755dcc0dc1819807b3031397f869c54eaa957c54bfcc5f1e17f97998bbfc0a,0xbedc5f4617b98038c15c20c02d1e97fa08e17479392e3d7b4202d6b18038befc5f5e2f9f20451c2d63245abe049c05d7268e182193820f762d5b1aea041e10830c962b97cd85fe22f3b178381460a6304f3a5d16cf970380f107b703158b55d42bb2a02]) (by decide+kernel)
def stopd7_65:=stops 40 [0x817f2c8e86c55fd7d0ede3f8047d014dafefde21c7f29b2cafebd8fe110027e6901104adfaf21bac6bb8fe110027e087fd6f6731aea7fd73008800bf433d7147f003facfd0ccb26b78d6d1fc5c492dfad63f8027efaf60cfc5cd979ceb0bbc933b63908bf]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 325 3094 [0xc12dc8f0f8326c195e0c31113bcd2113c0335d2121240cab3a019ec8d08638194e1064f8481486518b6193642112dd1471088f8f4e0b3022f5b5189deda160117ad8b0d76c239cca3821976d411c10d247106082e98774b2abfc239caa11c45aa47cb52d025e348f328aeaa739d5392c447ac712aaafaa7279d5392c772494e2,0x3a87d81c04140806dc0465884b59b0d3e2d674cd206fa0d462f631060865b816a313aa33d81ff658ae68b796ece32cf79a7a705ab7890f34844f39fd10e836e09ce2b13e074e20ca388348108193e032cce929]) (by decide+kernel)
def stopd7_66:=stops 40 [0x68ff301048bec3c32f4bb088fd8785bd2ec7f111f0b7ec787f341197bc2defaf08dbc032f0bb607fb3032c31431a7866c682450f0b7ec58fe2ca9bcd2af400bc1f6fd891b0e3f880a7e157e16fd851fc2753f0a3f0b7ec18ff3bc2fbb023fbdf845fde7c017e363afeff]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 245 3101 [0x84791450884cb28e2259054e22282104cb4e24e4784714afc348f11055fe0ab61a063d492876319d7a0db0d048ecab6a51e233944b62b17766f149bc10900611c42030135ba9c7494b58471d052c5d8c160a5886bf425b9c710c71462411c51826b4083196e8e381c620d03b1e1822a63c00a11c41c60865d8754608628c4824,0x2250ae6b3eff8bb8f441425]) (by decide+kernel)
def stopd7_67:=stops 40 [0x8fa7b08c00095fb609b0a76f6116091fc01667e296136bdeca8fe1da9f89884daf7b261fc033f0431b7dc5fc704bd8463eec030d30137b7dd873b7b18f09b676ce2717b7991fc021a4fca2023fcbc4e27b088f7e010d2fe511f7c11fe346717bd913f]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 280 3112 [0x803eee65e0048ed7108bba04fe4edb39882e0a3783b8ca648b80466420deb9cbba14cf5ce59af39e31f53ce59ed0837ae72d1473986f28e679bd08140a109441e01e31c22a710784a3987a141b00f14b9273c96a58c630de262abd3d7826618045e14db9775cc119f2afe619f6ca399f6edf34e67bb4ed883bcf08e679be5fd0,0x204df6c0a89541f67f12a27507d4c638843bcfcf1763ea1055324054011785cc667825b8b33c48046da8c40a0437c6084621bc4e]) (by decide+kernel)
def stopd7_68:=stops 40 [0xd2021a14da11b3e3fda440859212ef286857bd9d0fe69330384e21305ba7b088f7e013621a4488090b20c43c20e9b3636646cb87fa8c30cde62bb09b14cf5754023f30bbcc3ec26c52fabaa0f17facbb954af7c93f58136f7]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 324 3121 [0x167718839ddb041efd98818de21c4f62ada668b6b9c399e6ba11ad5b030e34620ca2d38af0c37c082b885cf88065daf14a2e0aba12770013c186d84316be33571061fe30fb2b0f4eeb5e95d061ae10e89dc10c62e79f8c159e963861a610e5afc620c3dc61e65718810b3c19caff059f1a38e73040a2d821462055cde51ce66f,0x183ac0f6d4606851acde11c41a06de31006624e4624612739866f17b48740cd71065b128cb70de2fd8db11ecdf186f3992e8167f2056c42623e311b4600f9859ec197e48e5b048c45c101b4407cc9c31131bd02621e811a62162da06da33c42ede]) (by decide+kernel)
def stopd7_69:=stops 40 [0x19f8218dbee264dad00e95fcca50ba5327fb561fc01e67fe93f825de7a1263eefb520983d5369c3fec61a60c54a3c98f8d189af7b4a993fbdf845fdefc0274434bfa447ef049690505212ff283857b2bd1b463f8447bf00342ff]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 269 3146 [0x1ac379146da9228db32db5265b68927d429325c51472d86086396c3416c409ec0691b378a59b60851135edc62168a9a71805660420a6f4f9c9bc110267015982393cca386f35f3d19f22429bcb79e204dc96f3c373af26f22ab7acde81b66514c518cc10dcf3257b4f28e73037c60606f578046618e20088c1c9bc18c0c8a7b9,0x52dab729c428c42101bc1efc92a8b6838ce618738c18c1421bc0a2515b4a53886d9236d4b08e20e6a30092c06f0b69]) (by decide+kernel)
def stopd7_70:=stops 40 [0x3f53f8460048cfc38d7fe4811a9f825fc27d16265df6dc7f38941894c9feda87f08c00cfc29d821209bda85fdfbe82fe502996fdb31fcb751f7e427f400131f3fdb11b5e1fc0048b1f22941014fdfbc2ad7f29d4cb7bce8fe13a81da8fc04263e1ae7fa69cfd]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 277 3152 [0x11c110d2e681464ff39a041398256e317a2e4ff6c8d4bb402e6356b6ec1f0c46aec5192c418d39d0e59283b6ea0c39882da0d7305188473574ae97b50531a32b8e8a4b18ea710073837a8cb60815c319f204416d021105b741082dba0a315b750470573408c67c0220b6811cc1464b39a318f0948ee1ab98cd8b68c66c089743,0x3e388d516d5b40823836d388416c43420b6810db5188416dd044b39a4]) (by decide+kernel)
def stopd7_71:=stops 40 [0x129927b1714fec182e6cfce7585de119db041114c9b7e3f84446608bb3fa8c7db9867f319dbef4533f10557af9f00119fc65fea2185ddff4527fd8119ff04c9b7a045e9fc07467e3e282369fc60c0263e7fb761fcd0467ef17f14f4ac9977db97f]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 338 3139 [0x5dd033fda386f40a0c57cce5cff8c7752fd0131bb0bbc60813381062b641cb9fe267c403cd03e9893d98dd8c6bd3fc110798ab9998ad715a625677ebf3fc4c6dc636601f3207cf0317801f300bee0436c9fe9c411ce606f945b52cc6bc9c518ad8ad867abe5836c9fe9c420c54c83973fd18c58403cd03e5893d8a30520e06f,0xf960db2da420156eda04639e31cb01338b692712316f083c5e40fbe2513fc310c96639e467d2002232ba316b2315b9fbd9a3c569fe0fb606374ab05ff2b8718e234088cec624038e10c59ccc327f8038e1231bb18e5857457d4ff03c4c58c62b5c5698979dafdecd31c73398e18c6fc2b01f35ecd1e2703eb818cc00f9817ec2,0xc76c33120c75c5ff10050c009f8238ada8c4af960db2da9662e618e252c31d31bc4a]) (by decide+kernel)
def stopd7_72:=stops 40 [0x2505aa7b7bf1194fef9f940011f5f7011b3a2c0ff940831cf9ec223db804d8869122020f74ee2328fe50063e9e68fde1029fe5022c7d7cd947f11944a00cfdfbc2053fa454a0430fb7bcf85c4c03fe50c1253e7b11944a0078f9f94684af49fc205008f7ca3c58ff7]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 417 3191 [0x6b640d55129390634322a1449ca206c2580552a7401f71251486f23144b7697feff81e41dd693030b4f30bc0a048e432838a71d953ec09fcea3609369d657b4397c89d499a7a450253394239e53612c02899442c140b2ced1452818c82d1641154bff24fb662502f7178a502483142492dff96724e7812f8bcca8d87d3d729a,0xc5d905434ff277b67d03bdb18a4e73772277b5de7a406c110d318b5994d0e5e29cf942db6dd87734f79e8bebb249dad093deee11c401eb825392e875b5d4488487a24424e86ba8e96c623d24763e4c6239ddf43a1a74b41d97c621604a6361e9ef462a0a0d68ae09430a1fa9c56e1225ff165db519a880bb68bbfe1f5979aa87,0x996330957fc09dc62b18834004a614355f50362edcbe807b9447a01e4b305320a3e96a8ea676aaea86ae593c9a7b35cb103667f957f]) (by decide+kernel)
def stopd7_73:=stops 40 [0x250a57a004653f13508cbf985de61f728527dd82329fee08703fe51d0a7b342329fa3183c5feb1ef28aa53d844009e68088f5e01222d22250e7d0cd56f088f7e017fd88fde69222d22250e7d0cd42053fbdf88cafe102916f33109429aff]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 478 3248 [0x52a121f2b5812384a3faa3c1a25957ffd8d55ac097ccea059a1590f444d7acd30f4d755ed401f7005961377012443c144bbfe4a69c44887a24424243c3c244a0780784a6c6a074350397fd22aa8ffa859b04a0129a3e803e325807fb7ff5c7c3c4f4162028452ffc7d1cecfd475bfe01f9c157cbd3e9a17fe286c7cd929c0eea,0x81ea4104013c1e0cc85515538a8143a0d4afa3ed1dc569a00a231c0f4e08788903d9a0aacf032b3faa3ad1020502a20288095381e08f352068c67a85005ae57903d9a0a818fa0551e683fc523357af605ae98c47ea86bceaae8f344082a8ea223c17a90902411cf5099ea6af25a289bb8c7130909090f4e2095443c104ea2120,0x91206646a92a9d564028744a95f485aae2b2490f17ae2a050253009440121808a200f08e2b807361de3051e8863832c019b02107c886a068e74449629198033600f5c84500f950d537aab99f479a048610c6332154554e2a033683551]) (by decide+kernel)
def stopd7_74:=stops 40 [0x10aba3d38dcd1fc54d0f0abaefb963f873a0c78aba0223df804d88691220242c8310f105bee4a2ed86e3a113905bab5a6e28fef7e1cebf8c7a7e11684fa82ae16e9fe235370c4653f88d3fb426a88cc11767f51860dbca0130fbb]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 465 3229 [0x8f3bc6195b8ce8c673e339b19cb8f4ce3c06e34ce2c3bc633330b00336575ef1043ddcce8c19898cacc068e74ce4c670e4661604233070a339f0661e32af02259d1099cd85033334f19818caac0180804b63deae00cda40ce5c240cccd2c65fe4654e33932b99f0dc681e032e1338f07ebc1999a38cbec19518066d2819c03c3,0x4cf3dec0052c19e58496678e33c319e99a1da10e6ba33c4ceccec02a30acf0f620b46b8c4677e33bb2713bcb39820c63313a31ed2d742676e677702c712c518051618e21233d09cf96ba25ccf1101518419d9813b1cf059c587b33630819d79381e0866ce8c0f011267ea405ae0f5192c5fa6db61568a1460799d5a599d3833,0x1036e2d03ac34077a6c34032bc778b59ae0a7a715b8867b4f1c00e7273d8bf448e682382d2640a13ab2021b2467fe33fb461bccfdc2d1e0cc70a3044e9c19864805dc919f9877133ef462005dc6cb4cf1d9e233eb2033e71b4d467c6133c3099ef84052d199e267b677192ebd168b19eb859c63e035641ed08bf6267a61d10e8,0x1718680603868162de809fcb9a113d382c423d]) (by decide+kernel)
def stopd7_75:=stops 40 [0x189f09f9cdb12f439d9b9cda25ea770d10e763b18f6fce8d3f8c79a387c3df845fdefc02744349ba29b9e9690505212fe310f045adebbe1774089d3f8689c6f6f7e1cebfbdf8c7845a3f86893eb7b5d9389fdefc63c9f53f873a83a0223df804342aeff]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 427 3331 [0xce7d8cfa3325cf335fdc8c88408cc373ac1029e9a6622e63bcfcf19cd77699154b3d10810679809413b719e27469621020cf39d709139d0fff79c609d98cf139f67ca707f8982e0894f54771f139d0153827de66b84e789d7a3047fa9d74e0b0740adc11c3602c7d234a5672a50e41083c664c330c066585c623dc8882c13607,0x8c426a8cb378b963af028f27aaba8ff00a9c94b100a3c94556d407fa52d08ff00a9cbd9606c23822d3613bf20a82756f78a9a74504640fcf92a6852cd7153f291aa9a94a8cfe938c43e8f1b93169709dd89d44e9c9a1235e339e6070697631c10679bbcf0ad452d4f3772d1b4f3e5e7ca9482c918dcf5af2ee5cb337021ac2c5,0x1494713a7b8c11686381a0ad40996426aa24549684a5a00fcc8022367f9849aabf69c420427aa0c44b33e80fcc2022300f344aa9ec13]) (by decide+kernel)
def stopd7_76:=stops 40 [0x3efc84fe8001c3e7fbba376c3f8084c7c35d7f9c9f4033f0431b7dc40e9389bb23f994a1749c4ff75c3f803ccffd27f04bbcf426ee1ea7117846ea8fe2729ec228344033b7ebd4848a0d104cdd346c61a60c61ec4c4354151389ec121620e784bf]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 394 3385 [0x6058c5a51f66f979b60562828c77971884a39408cd183fc0de48a901cf013da6dc8c710288d4027b0272c974c4039e12db32c99425abfd9a5027b0c2ae2b6d8d5bd65d313b92547c16d7da0071c1bcca237db26511bed47034251c0d0912718835ec6222a0f62d9cfea3047d1e3b02786911c7029671c419ed382dd5735c2477,0x63b47757028cea60343484d2a60b5d5231cb1da62a0869574302db49ad67d5d419a81858c46a9174e81b58ca6816d8405ad4b951d4f52c63880277274f62e310a3398b10a339862018d67a40512db488a0b6abb3eb3af17104075ff1766093ef6ff97cfacc685ad5d35da318daa2add53d0c88408cc97e507987bb5504ef0b0d,0x118842b15aaf19cd2b89eec66c8e99f570edd8cd76333e0884840900cdb9a04406d0b3283]) (by decide+kernel)
def stopd7_77:=stops 40 [0x22ecfea31f6e619fcc65e676fbd14cfc4155e8008c7e32ff510c2eeffa293fec08cff821179c47b30fe03a33f1f1411b4fe30600e1f3f7b10fe68233f78bf8a7a565dc3f4e23472281c69fc73540831dbda8388331049fdfbe82fe502716fddf7f]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 485 3360 [0xdd78b8815583d388408348f20e58ff34ff204bf0a04b700f3428a9ec0b3c8129aaaaab46abe00a9c218c5ce31270ee6ab4d9779347faaa9aad8258ff02a702e99821195d4771fcf18f96ed62db6d00d58d55c00d585c34eb020b96548fbb1f4456daa3e6aae44b8c41ff041aa99d0e581a10641605750b10a3398c64b102250b,0xa8c40ff41a4f85024b044099c69365189388408349720c44b33e80d7c2022300f3425a9ec35670ff051dad55db49340e5c201f320d24ccc13d527f8b39ab98d5bc95d7c05dc29aaabea5a104d5ac83c7fab0dd78b881a183d024f5568d5ac3fc4242b989ea67cb35670db49c49c48b61ab18420356319ea5a104d57c83c7fab2,0xf84d66c09a603c0ea6aa6d11e430ff035f3a6b2e0088c1a59913fc475579f570e8f68269a3467cd55d0403fd08d64c08038e0d2bc21a428d63c1ac5808cc900ff106956406ea6f46b0e15d01e87f9d6d555b48340e5c00f9834a703a72a4ff46b0667357f1abd8d5dcaebe23c7e01770a4a8d7c484ee9023fe31dc41a51901da,0x5b0d2ec840acc697e08e1d2d43c8e1fe098e33e08696e10c45505ab8b11ac]) (by decide+kernel)
def stopd7_78:=stops 40 [0xc7c1166be296bd876a3f74018f851a7f740997c033f48c0431b7dc2c58137943f803ccffd27f04bbcf166eecb12f7bc63fa1a804fdebc12121a824fe111efc02ffb11fbcd2fe911fbc120c2151de147f60c17357e713d59d89a8447ec13f808c70fbf]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 258 3376 [0x79a7b83c48103e7205af03cd75c3b826ba61066b9e40786b9640846b8e0d70c069e60d6fc1e1add80d3bc1e1e1adb80c50782fbfe3f6d07eff1d821a42b7fa101c3c14b48d35d31e8d69c32e4469a60d68c09dc0d4dd6cd6cc6b5e0bd6cb4e20d33cccd6ac23de581ad38d68c3b807361296203207a46b3e35875b10267491a,0x35e32b8235ef1ef0cd77c185e9cad9a835f707881461afd857331a08d7ec08d7dc8d7cc1af7848d7cc9388d7bc0938835eb1af38d78c906bd6120d79c6bbe41af18d77c9386bb618e228e21238e08078a33d]) (by decide+kernel)
def stopd7_79:=stops 40 [0x131da6f88def1fdd31da770481a9bda37ac05c53fc6608bb3fa8c30cde62bb00299ec65fcc2ef317b14bef0c49bd20f17fad8977de70fe11801233f14d5fc2d53dbe7c0146bfc93f58bb8c4a3f0db6be119fbe7dfbe00133fb07fbc058829cffb]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 305 3231 [0x8d6fc28c41e6b768d0a30d3fc89feae1adb82388113f8204ce4b199bfc346c7e0d8ec6f1d11b1b89fcd8ac1a36331b17ada362706d1c37a362b1b139e386f48dfe1ed1c37a53fa7049fcd88c6c3ed7fa6c3636171af98d79c6bde36031b098d7fc6c1e00ccd1823b3feff1360b1b03a7f01a71e8906c060518ed216a35ff0bb9,0x6cbe74418ba11c42102d39a8d96c0812b4212049c41b118d95c6ca648408d87ca30d86c84100685715e6c7e36171b2b8cf8032e5727f879aeb900cba30d84caed1c7704009e363b1b078d94c57c9fe1ae7855c41b278d92cac3c1271236331b05b3e95c3d86b9610121823881079b178d81d5f27f86b8643b86c8e36432b0f4,0x9d4074e0719ae]) (by decide+kernel)
def stopd7_80:=stops 40 [0xe834410539f3d89ca7f0d100cfce951fbf5164dfd00cd3fc34452d7bdfb1fce949fbdd6a4068851a105d04e53f8688067efdfa93fa4506882187dbdeec0346e2105d04e4f23dc8068fa4ffa847812ef0d1649ed60f719108cff7e537dc12140ff19118bbc1447a6fa8df37f]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 268 3480 [0xeb059b4d396a310858c37825b056e0bfc9242386f10da12ca12ceb9828a19d6ea054a4ff1828edb0e097dba807dc4a645258aff18b6cd8241c775c89814091c29362ea6263a96b84548520ca03a01296cca4164a2051953163258264a9405d704b626458c96214253228bc848ce4d88b64eb92ce68238808aee311ea18e48908,0x9a62969dccb95edb52a02895006011798b29c56e48471332cbe71005666c058742823685c]) (by decide+kernel)
def stopd7_81:=stops 40 [0x2725f8440074a8088012f10b44c344194115441d441b5bc2200d49fb421689868832822a883a8837a902729fc344233fd4916f4bf1fc3442d53dbf7ea289c023f868ac5df7fc7f097d49bc4e53f8450688067efdfa8123808c551c0422aff]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 455 3528 [0xd147c5e42425a8fc8bfc43b8c4094d9bc9111d884a2e3308e3b0381bc4afcd69a72ddbd3831880e06f5ce22ff23e1b037814b63b34b31e0542b1659e8cc4aa5007ed3f814db4b29a939d9db76048e025f01b08e6d170aed9b17db62eeca9db3f55f5403f66647c6d81c776d2942cc07ed1f9b67aabaa01c22db254ddcdb62cbb,0xaca6ee5325a5fe226d81b92d92984725926a6e0b6c8d40a8bd49e687396c955097d01fb033ab3007dc0165913ed8c4ee9d96d99ab2ac2a93cd139d3b2d58f8db03a531f9290a814ad48d1228773cece32df963e80a4eb36d1aaca0e06c0e0052da76065900a250659ec8fbac986c7c765b426c228a3e1222eed88c6074aea130,0x375125445750ab685b27fa8f4e37adb518ef1805b6a52b1a3ba04a31538adb161485515ad8c5feee9896db16ca42a56363e0b376c5b61b0ed663f22ff10ec449b37ae7117f91f08a6c0de9894641671f9b6a5a281b0a66aa]) (by decide+kernel)
def stopd7_82:=stops 40 [0x99fb6b1f1bbe040a3048f8a138347f3a7009f8b28fe693f28474e093f8447bf008697f288fbe0862d03347059ff8243f63d3481463fb1e8257f81c7f088013f04316fb8300fe013f2880864d178c04e5f0d38140455380cff139089f]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 344 3405 [0x80f09b4e739c0b8016b3a8e02c211080b58e06c702e4702617f427412f8c57f380f01cd74875080b38380b2b7bbcd089e700e380302cdffc1f3e04792c6ff61002d641bfb902f58bfb687cd8dfcc92fe6b03a059fa6d9e369b0071d9bf58b69d9bb586621da41cde6fce01fb5b8fad2bb371f1bf78022f1ecdbcc6fd6b66fce9,0xa2c7d419a637f33b0d6840826b81c219d0756382b58ba09d0383f0471d428360e88368e09c00d984146c168e08c707603e706e1e4f1c198e0bc199e1462380b063c96399c158a39ac59473580b1657e17f315b9c138e08c57e08b46b4e0b108f440dba04238add0673f410703e48d7e888420509036e9d1b7122dc51e7036123,0x838471c118e05c7016f4e12c708e117d7f6e3aebf3813072fafcbc3b]) (by decide+kernel)
def stopd7_83:=stops 40 [0x22004fcd2025bed22042c90992ee3b27f7fa17a3f844009f825bed22042c9083d577e150e13422b20f5e114e0f0fe63e33756d27f319799dbef4533f10500cf4c7c5dd5b47f98bd8a5f5e2ff5977e49fac5dc24cbf82f810fbf]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 398 3590 [0xc93d3e9e70be4df4267e31ce70e0ed9f3de2b866d852ab750a1667bd021050339cec6086810ce30c515d04710706eb69c10e0cd5f15c470b60e15cadd419be1ca9d0cdb1055611c41c1790472347bd6bcfc47108407188382b57e311c298384f2b1383f1ff358a3358471d0c335c49445a705f306dd235a8f470963827126fd,0x4e26c2b6d4906ebacfc4012b8042facfd1ed0eb80406451c439f8040613a8f38970211b7a1e67009c498e1bc70ce09ab023cc6005acac120e25c712666710638731c358e18c711e388b1c438269c0b17f01c320388320581c3f8387b070ee0e1cc8cf85bce1bc70d68c42b748e19c8e18d6f0042c20476deac44fdb89462b007,0x71c38b3268e20c138af0ee838cf238bb4c72581c5b81d9538cb1c638e30c19c5594c70e29c019c5fa30e2ec2716e28e233f187146f7192ce63bce27c201dc70e26c8dfe228c11069d071664715e2f9c5584e29c71464713e0c]) (by decide+kernel)
def stopd7_84:=stops 40 [0xb13b866b6700799f8dfa3effa4fe781163edeb07f0cd5bc2750e801e3e7f607f7df75e93f851a1d0266f08c00cdcd301426ce34a793bbdd8440f15ec027669012d7691fcd02f6fe6591d2f7097326d41d942135edfe42f57b16b64f9]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 610 3636 [0xf02841734f919918ceb46ebf0c112af9753010b495f88073844620216013f052a86a85e40ba692299b4e414235d704cdfe4f944518220c112af19923b0d092ffa6009fa4b6195aa25497d3498a618999febdc2d09617ccfcf6830203214a600078cfc4f2585f67cfcf60604061021407044a956981719326324b7012402036ba,0x11faa11d53555544828c704abe07a1c98d5cd5f549699298c5c2f949d4dd5311daa0aa4abfaca28c3024ab61e832619d6035156b54999a82040f3f927aaeab4a886a404fc027e46154ba9a7185aa6aa8255703cf648aaa6abea7b07424919004fd181c4001ce25487d3afe58ae68b796e72acea6a2266c013f734f0d8611c013,0x17eb575053e598bb5f97af50943611c575026b0ef3af5114ca07d376c46d595076d5d52650d82caba9a910e88b04a8435faaaa170958c3d16010b6aa978233e9a9abb0513b51496a29085478deacf12a2898f49cb111e654c5f293a8211c9013b5004fd2e3d39208a4013f0a3d0a18aa0ac6240867780d955fd52642a89d4bd4,0x22de7bcd3d381eb00bef008bc18114d17196e2cbf9c62b73725e9c0e2c0bc348e0be60a78b48d67a25d68508e2ea870100a114ca1fb6a4d8470bf9a053d083b6f2ccdcba1cdcfa3308e]) (by decide+kernel)
def stopd7_85:=stops 40 [0x3ebc2303c5b78065e176c0ff3cc3e52defe7c0cb0dbc4edb38e6b029d8212c0c7628502689de7823371bf2ee0ad3670af5de82cf207b9e08cdc6fd3b8b2b6734a9cf026ce37e483d27f1654de6957a004cde118019b9a6022cd9c2c5098cf22c77]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 502 3678 [0xba851ac1d101d1add0dc6489d03a5b28c3611c91d45f3e80d98e93ca65dbf9cf401b301f366c0e92c7535e76c82e4ad61e9311aae9ec60b0f874ae532c0e91c6c474a60f8b3a4f1d25901f059d2d7a1b20b92b387a3ca2d4e90c746e41ea2f2bf10f99f0e91c1d21a443a747ed608161d1d80f9d1b893607fd8c16a59cc016f2,0x309d578eaac2754e3aa3021272592bd81ea34daa1d3a9f1d4d8ea5c20ea2d9f3a831d3b8e9cc7b9775766d4ea6c752e3dd19f03a6f481d4980ea3c0b41d4590a307a7ce8223d9d43b3e0209add240e91c8ea0ce9d3f8e9ec814b9735095cc0f4d82f0e90c74ee474e63a6f19f0e9ace9d338e98c74be9735256f0f4b895542c3,0x1d7f845875f641d7b915fc612c787afc02169d52f7d5cf0c4bcebcd02a04be2f7f517dfe75de3aeb00e1a47aed3aadf1165e75ce95675c63adf1d6d859d69a630eb2c758e8c3ab32707abc0833ad708eafc2ceb4c9c90325830f55a6543abb08ea9c759e2f3acb1d638eb0c901d5f91d5d8ea9c756e148192bf87a9c1f9953ab,0xf5b89750ecec28f3b371d998eb4c74de39df1d9791d218be3c4ecac5ea3d7a902ce92c74263a0f3a6ba9d8b8ebfc8f76be6d39db08961c3d662654e98c73ae3b2723a6b17a3b23179ce980e97c76261ec706e7a09d8f859d8d8ec5c1f3b1312c987b0ca6d4e9ac761e010b1d85bdafcec1c5e8bce73ce8b166cad7e73963b03,0x16749e3a171aaa76363b0309cf181258b]) (by decide+kernel)
def stopd7_86:=stops 40 [0xd4489116ad0a7fc46045a64ebff1087e818cd77e1f1fc017e83e593b91fa3f60cbc2c4c78219b9f3723f1fcf305bf8747f1113bcf1d4a770037e8ff0d8fd7a47f7bf0881e2bfbcf804ff865385d3025845f745f545f32f4be28d0d497a22b47f3411579e78ef]
set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 362 3791 [0x2780e9c870ba50cf30e83f395831da3ca95af574379b56a2ccd641b2f367c6880892cd958f658b28f318253921dd17201cbe44abda4d48632cb40bdc5e259179dfe480e99328cf03ca6109bb03f18074c2660df120e214f8f2ba47b4c03a61e5737c91e5700e993d38f41b8cad58c7f5132abaabbacaa87febd49d6946588f13,0x102c4207b6c29162042dc18f2f58c229b002a163d04732d4d8c704b9f315cd5407c9091ed5f5490017b0b2d5c9543ac2ac6b19204168c45aa3da852a9b04a087d54e1b32563102a30d996a01f40817ae6aa735a0c419ee05a1f5088f59581539c5627c0e96b828f0371824b3e1ecf5950f3394c780148f01291432a158ae5415,0x11e11e029c0d03dc6058058c4080a6fa0164807e8484733e9c427c405]) (by decide+kernel)
def stopd7_87:=stops 40 [0x5fb112a1fc10e0b6f5fb4e2948954fe0a24d5bc033f0431b7dc1254fef9e9fa59a3e6afe376313e844009fa45bca2fefde083a51f2c3f820e956f00cfc10c6df7105ec2953f912a0cba7e2aa8482317f7c908b61fc82ee1180054d9bf13965df8943a080440045abf]
set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 341 1974 [0x477ae159de98ef2c11de3bc71ddf8eecc775ef19a77a6e69d3bbb2f1da1de7b5a3bcb3a776e01670778e08e3a12c4f3bc30777e03bbb1ddbb59dd98668380b38402775e7443c79dd58051dd3bde01820583dde08e233e773e7401b32360b3bab0c60f75938774e0f827736162c042de3c146068160f7388f0411c40220a940b9,0x3c070babdd036b5b2d871df78059c1e018d89d18c112113ceffc331f604fe40277f674439dfb83bf36bb7a0efbc84e93d1df58ef9dd5355bfd1ef7296e89df1903f984ef6c20d002d674efac20fdeb7f798bfbae8bfc6279df38ef8c8235c0fd618c74ef7c8415fc23bdd5b5d5fc53c56f3bdb213b6e9089e19f6425ee84779d,0x3c0f3ace2198217860810ec62753a3181f9d17a703bb6d7b42ea102473a8f02c16c78efdc02d63c070b81238f00c06163bff1dfd82d8b1df997f]) (by decide+kernel)
def stopd7_88:=stops 40 [0x3efdc2ab4fefa6898e9f851adeb062eebfa1f82217b2cafa628febfa87f2808afdf9e2f609b7a628c406dafe111efc021a428bf866adf6302ee4ce1fc033f0431b7befdc5fdf7c5ef027f0cd5bec0c4ee110027fb10d22447ef04382ff]
set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 295 3844 [0x28d366c4c3eccb68d6a64b4e1efb2619fe08733a0c88b211a45046508ff1b2ff6093694f08e1b2f0e11c764d97870161ebf24b7b1435c8386601fdd6f0059d6e11cf6e87c5a1517d7ee883b53b6e0085839b77dc8b42cbbae4d85eec8cc0587afe4409a5be4358c71462229ec63a82392e92e86c6382e8e86ad9ba745c097c5b,0x270ed5d728736a45edba453d572f3929df79a78248891d66e599b82083cc14f924b7a67bac5ed3fd05ac40ae89e385eb5228c1101c11142386dd0132868380a54b60ea5558f10a8d34dc9ae4ca1a0605d53594cd6ea97522ad901b30a26d05cb2de2]) (by decide+kernel)
def stopd7_89:=stops 40 [0xfa824716a110a7f34abc7d4c08636f1f54c947e8e28faebfd6189ddefc22078afe013f7df28bfbef825fdf7cb2fefbeeae2fed3fd8ccafeff64af711a1812fe119fbf3c15c6de33284ae7d8c18141a2ab5fd31c7fc561fc033f0430aacfef]
set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 378 3873 [0x5cea0c09fc79b674f35c79a63ccf1e658a34c0f799046d8598798e479861016708141c42e9e5f8f2ec1a2674f2dc795e8f2589b1026b1b9e598f28c1a1e3c9f00216455757d4f2bc79563ca71e4f9d1010b4b3cab04713a7b40794e045b0c5474f28c1a167448c4059c2c3a703e1e820825b8275315347da793e13c9b1e4b9d9,0x1b07a06d6e99439e8b8f44c8f40c2f6c3d0f6b750a7a068c010b1e85b54689e78f32c1a4674f41c27a0645f5f80859d3b53cf33b77ddb802160e6dd0f60b41c2381dd3cff06dd2f0e83cfb20f3dc83cf32112e3109e580d1f7b410ee775d1e778f61e5f84346c1e75874f36c79b6740dac79ce3ce318a9ae79b63cdf07976034,0x4f09783ce7a867404387cf53c7a9674b7a70f51c5ee81e9d8f4cc7a5e3d431e9f83d3707a568c3d3b00b33d3707744027a6674439b0f4bc1e9581d0e6279e898f41c848026b01b0f3ec79de0f39c339e6b90f7b834bc10f674f49c7a460f7101968f47cec6240dc2a481a90b5d26d7cd3cf7217778c3cd301a5674f33c1a4e3d,0x3d5305e20dba282fd71a3d]) (by decide+kernel)
def stopd7_90:=stops 40 [0x1fcf61839ac0a76084b031d8a18d0631b055b6f08c00cffa30d30a36f14765804bdc62840558ff04196cde6957a004cde019f822cdbc27503b50015fba50263f187cde013f28808abd38bc3f8218dbd8fcabd1f8b28c5bc8847f00868bf1f528ff]
set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 262 3925 [0x92672e825f1e91eafb186c6c55d0f55d6848093a9b2f3d5137752f4e9781c042dac4d54bc386998254cbf80713a3ea09742396e0e80b743e21596a2bff40a91ca8eb011289d424227a7150565aea4dd5189d411c407075981ddf503188d7741d0dbb1945103b6e126a3393512282d17c81f191508e1ff24e3921216505ca141b,0x134f592d987c3c1a769755955117b1412fe62048e425e83024714d9bcf68a6bf8bdb2f1f0b069f8ca12ae5fc434ec5fb6aadc94c476c25fe8817517a710fa3e0ed551427488ed]) (by decide+kernel)
def stopd7_91:=stops 40 [0x987dbfe8c1484b2066c3fec08cbf826f341197bc4de68233f78870281fa9fdf5e1181e2dbc02465fc629bc230033f3451b7bae4518e82359f84fb16146ee1263101ae511fc36db7bebc2303c5b7bebc0304fd8176c0ff60779ef043051cfe7]
set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 352 3948 [0xb0895115b50d89d41cbc516a326f4550702a4e07010b3a17921d836ca315395096bc3e060d470443ae54dd53d18f1239a12be609b853ff29c940fff9657d68beb60a993a97ac0adbd9a992d587bfc986a18220c099eba9106d095b4b32f4c0c2d2bfb9674aea499780519295b28a6061695fdd92f4c96dc3e2675696c95ed92f,0x29ff25c30f8b8356c112674088694dd88a93883ff6f22b1a946f8355c111e3feeea112d29b70458f740d8e91ebaa9bd631d04ea361aa6088b00b926d096b30ed8c1624e3e52d6e9ff8f22c786a7a304259cc2b5d08e0bd646aa611a1b4823d856e8ab10d750b046c5654352c1f2a5b07504b184b2a05f95750cc8f5b50447a89,0x259ba84713a7b521ff3752be4234129c3002d64c56ec9ff016b06b18412e694e3a1cd9fa8089028142278ce449c2f501771a085c08fc486af9d10c503fec56]) (by decide+kernel)
def stopd7_92:=stops 40 [0x3f0a0deafa013f48851025d014e4fe2e2b79a18c4e350ae21fdf5ec19f8b98c65e5ea875640db08cfdfbd80c42f507563fbf78888c4e330bfe1fea30c3377ddcc67efbbbccfdf7a299f8828c67a4b283364fdf3e1181e2019f9818f7]
set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 451 3928 [0x1eff83fe57e3540f0a73c02d63e8b1f43856e9f418ff80b5835dc0130e3e7f06b5856e84c190ef81efda3005ac091ea1f359d12046cf7dc1ae6146205d09837b22a7c7e0ff87be6667cf604173e7707ce60f9bc7cd6008fc1ade7523827bde3fe4b3e530820367c7e47cce3e633a7cbe3e5b3a7cae361ff0f7ac3233773fcc4f,0xa3fea308d4d847890703e636b3dd700a110325a1c0f84c2e880f96c6e5bc4080e2369d0f95c22ead68f83c285510188265c07d36740d9f0583fe1ad61999f8753e7b01e53ae75584c9a59f03835fc112a084c7901e395dd4078e04aeea03c7027d2e3e0306bd80fa4c5b22d51f3b9d098b07d1e03c70201f723e733a53a63e53,0x701f6786f3c1f658fb1c7d8642f588fafc0b3ebb01f5b8facc16c61bcb0b5184f9c7d5e0472c09ed937edcfa8c1b86c384205d09a33a21cd89d40a113cfa7c1b0648d88174faac7c5e3fe796311f3388fb781b23cfa9c27c3e0854dc6223cf8dc7c36f710eb503e631b3e331f0b99fa874fa9c5bcfa8d1e6cfa7c1f2f83e6747,0x1f898107e1e160e9f858fc1c7e0611f7f8fbec1f7b859f7983f2c7dde1d3ecf1f598fbac7dce058de98fb8d18e89f7801471f6f93827c613eb027be3edb1f6b8fb4c9d016]) (by decide+kernel)
def stopd7_93:=stops 40 [0x1c723f9a4fca2023fc695d277088013f04593f844009fec4348911fbc126020d7e3747e300d71bd4fe1b6bd8447bb009b10d224428812e8084b53d86dafa111ef4026c4348910a204ba0229c142fd]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 429 4037 [0x8764a0748f9208592e88768148b378329c743037ca6239dd168bc7608f783b651656a7bc4f2a2d52f5765522ddf5a124a710654b6f782cb56538c74e54639212010c6741122dd448b09766304a95c5ea178a490e3247494e5165d105e1218482ce794e3a1880b4d3102e8a310654a62f0b631960b859f2ca6225db28de1a5303,0xaf422e86fc051c080b17f5a2101472038b0afc8a6510bf8df51b009ac3a2850d9302feb4f7881744f8c11c97494e3b21b1e8c1713df05eea6492e387c6c1b161752117808591144f6c2028085811785e1c5c83a5b269241427a074743f4c08770764a2fca3bf39651642a46aa47df2e92ee31c90909741122dd448b097641718,0x146b04e92055f9a0e83a1b4e3abfb43667c976310b1361e82843e]) (by decide+kernel)
def stopd7_94:=stops 40 [0x621337904fe632f33b7de8a67e20a019e985de62f6297de1091fa41e2ff5a12eefce1fd20467e29abb85aaf61c69fc01463fc93f590977e3b00935fc626127edda02ce9fc233f7cf8004cfdd5804ddd427fd8a746a11f073c04c4a10a2aef207f1a500bf]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 499 536 [0xa1320178660654be3f9b13f89fd8367c7e763eb33be9d078403b1ff78e02c292669fcb8fcdcffd00fc80760da01b8ff9c086cb900cc5e805e0ffac1cbd54686cd8fabcec365c9bf6e803e402b2013920019006c80461007c200dbd28e08b5384fdd18802e4013200783400b0c710e882388741204133e088d70975388cf8471d,0xdb726fda9e1fd780db31fab8fb3c0ea021838c743d1a7f560c36bc7ea60fb2cceb41162021a305d0f9b0f89dac619a7f4e0c7c7c1b563f4f07d8e6f5a08b8c42d39e881b70de7d8641b5656e8238e87bb4fe8c186d38fd1c1f5f96d6822c74368c28c4019f5b8379f5d8fadc8e85c900fc7fe60dc78a6ed3f9f1f9f9cb6ba23,0x69fe395d017c05405b202b856e8eb3520298fffd5f8a539a7f863f7333cd14dfa402b3ae9d0d9001c7ff666a8b4fefc7ede699a9013cdf9ce7a37ee88b1b4feec7ed618f68a6fc402309d5f9a7fee14f1a7f6e3f67352d404b08e03c1a025841b0436dc7ec63edb3b188d74047061b7e3f5f07dae585a0ba79b63e1b763ed32b,0xdde733e09ef11b26895cfe1c1f6f9dc0373ce8471d0dcb1fc783ee7344d0411b26a03b8349c12d8b42d050dfba7f161dddf2be37e85dda7fa657120398fe1c80de406b0add5ddaee8371c1f7193a1b860fb7cad38867480ce1dc46fdd5711a68ee7387bc0ee88d934ff2c7ef61c5680ba7eee1a26a35d018c1bbe57c6fdd1177,0xf38df9ef4364d3fd72b86e18fe4c1f759c568a]) (by decide+kernel)
def stopd7_95:=stops 40 [0x81d77521bb8460067461a56e8013777df909fd00063f3459816284c6e93b84e91620ed43f40447bf00869012ff6910098aee77e39047f09d40ed13140447bf00869012ff69100a2aefc7e3f84ea07697e28a5977e3d7f]
set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 376 4126 [0x246b0f7d18e7bf98a113c0f28e2040ada04af9047a20b621ca0322af69393cd5f2c1b60b9edb5188518803924399ac239ccde11c4b3d0c715b1467305191a967342102806124c37c8525818c104ffc028e046562a4f529cb71096f251ec8ed9c4747648b420b7a6a6df3e732de8516e916e256f41b04104b70473109e084805d,0x11c5714a8f788a92d95d09d7da79f3754c583a67cf727b8499f42126cefe53307450b42090928b2a02b5cf8f91bbf11284204dc9df889412a7bf5cedc577ee8c63a6d5c17bce7161f3ea41d9d6838b35c6833e0b03e]) (by decide+kernel)
def stopd7_96:=stops 40 [0x33f09d4fef7e117f7bf009d10d27229051f21a3028fef7e13abfbdf876851a7f7bf4813a8c163f85a93a3ad4f6f7e13abf876824fdc04b228509fc27581dac08c00cdccfd8146c48c05698811fc502bd0c27709d60769b740e8b74fd7]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 400 4157 [0x8074e21707cbc2d66141329508ebbd4fbf911283bf4e7a3a75359807563b54608fa3e560503c4511d307a0a140b00c620424743d133f5763a058d01145a198943b78b052f7a70ca2f9c12661820af7e67c5c87e458217869d042399f5ac9407c3b7929c407c30ed458f9380a77e6c18ccff34f9049ccf9ac666c4cff34f3999f,0xa01bde2a69d141191dd7254d0a44ea69a35cf6caad731aad96a4e310fa3e664c5adc282e4289ff9342473a665fcc116d36e31c1425faf586504da2fd69f3402204b75cedfd93bfd609dfc8b5fa6c110840e1509036e6c4210b0bae35e997985ba14eb90196a5077fe9ce338c2f3d4240dbc8cd2d72c34096e33586b476b5c16,0x86bac1521f41df881b08e08b5d8506c46a]) (by decide+kernel)
def stopd7_97:=stops 40 [0x3a0866e7cdc7b41d305fda341446608bb3fa8c7db9867f319799dbef452bf7420acf42745f8008c7e32ff30fb7fd74293f84e91d6c087cfdfdc382fe4ea9dc07457ee87c51fd4046cbf8c1ba007c3a09d33a3410f9fb449e8f17fac7bba0fd4fe67e13abf]
set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 435 4195 [0xa631195330f57bf1bf062d533abafa1457c975484a2846b02a146dd910842eff9a06de7bf4e8737df8eb40833ed3d1b94e28c735420029ac425265f410bdf88d6e55dfa16b02a6626ddd720e6ab5bcae0acb28e377e93175c626622dfcf7e0a62550bdfeb7551079efdbd53a1e40df7e20cf34f4ad41aa11f4e65ba14a2aeb9,0xfe31131927ea455288486b21faa6686a18869d41f3f77e67c58df8eca05890a43594132aae92ba55cf8f9dbbf126ffdf209334150c3bf2da105c59a1a8dfa41bfbf90499886b2237e8412aaaebbf5735f942a756be3e6e158210d7c599fa8dfc684efd025d60daa045032f7f18891333f54083bfb78a43f57b50449dfa5ce586,0x20b25ef4e4bfa8b12043bef8f511b0415114ec8a81fd8c129157a19414a0c5e]) (by decide+kernel)
def stopd7_98:=stops 40 [0x111ebc02726a725a724a44ba2fca16dade110027fb10d2243bc2ae25d17e402acb6d3f8440097a0229d2c99c027e91011fe472593b8d7a3f984ea7ecff1af57e13a162addd0d7a7239fc2741fba30adc3b42751a1ed43060b99bf74102c4fb7]
set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 385 4151 [0x6ec9047c28cd620e78104ac822ed684350d421320c9904ec831e5df8841ed624e235881ee0cf8a1079062c826e3bf07581fd1211e8207b8dfbc33fcd3d39dfa07b8da04841e4e21082c7bef51884482de211d141f0c633417f1ee6c421039d42031ef418747882fe0da103907fc082f6141831b1d005ec084060483fe5ee139f,0x58509c204c4c223b61d0f43d0415189031828661d142f021093c2ea1092c20848e75462142b1e8848618c423f0ea423b0280d014220ebbe91f18bd408484237273d48afc4280c1212dc422302119a3108bc2422b27050bc850ac9089c8226042237a843e8c4509d6e3b67519ac168266412320cfbdefd086c842e41cf466b050,0x1e8fa7bd09eca3109dc21398a38284de426b2133a31d42530c71098c084be0425b3a08424f0ba8424b0821239d38e218e212b90280d040b25841d42530a1]) (by decide+kernel)
def stopd7_99:=stops 40 [0x2f33b7de8a67e20a122cf47b4023f30bbcc5ec52fbc17f2750915df9441e2ff58245776091fc2d57b0e34fe00131f50122860b049fe427700c34add00253630d3133d884acc0c0a109160e7964ee452091c9e9132891011080804fe2647fd8868bf10104ff]
set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 380 4255 [0x4fec2be90a93aaaed6fb1a9addc8249c133e255575399f205aec64826b14ba0bab5c8bd656b548b0fc958d064d6a592f135a965dd6a5904d6a5935c84a61cfb182ccbd3823e8fa38143f488f1810c51750e51082baa310a1d8f4918c91df466205d45e9c43e8fa185b0c286e911df0c7242425d01422213a08917512212ea71d,0x1d5d0484257cca92a3315d2956ea32a4ab3a8eb4aab38e0a152d5d8c13d74668f7def2aaf20cc632a92983a9c42256a67d0d5d4e204b541455744204097a95f475750a57255ba6545ea96ab5899633bf13b18ae843a2542a3154d55dfa42819a9dfa7aba9c148408aa513a08446a251505d44aaa6abebd2aae305c510c3302ba,0x71c37915]) (by decide+kernel)
def stopd7_100:=stops 40 [0x39657b5492c9f5efc22fef7e013a21a5fd223f7825fd6066aee9a61fc01667e19a84a9bc53577e575ef955394c800b33f89dc09bec164ee111efc021a40429689061a89b2c9fc223df804348084f51fec3f800a167e2f2591ecc1b70012330fbb]
set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 389 4253 [0xddc6d49c432729681090c8c0805c123c5ff431f218d8225c204417f314470c7119ea3050a2396ba5ec4f422c56f402c50c5c862610c3c028e2348606661a0051c2d09e1851d60147218582388a39c860e044169e0e11bd1609e8606b7a01672b74227a1670c08bc1ab780f30413c39d0267ce564662b846aadd4e242fb482e82,0x45f21a9adc41f8c17ad381f41e84705eb35a1a7a33d047d2c1ba643430bafc5eb0f5382f9836e86964347086861699884e6201c24d433f06045ea71a2d0cedad219fbde76f74409e1ab7bbcd3c239ac05a2bf058dff3b705ba866e058ea19db5a43372e76f2f0d7188431f204af48666432f187385c08cc242863611686564b,0x356f77988209e6dbf42cb46319cc4f006cc1b3d4081bb610d2c21ab85821ab847b1886ae436b01f1d4367538d3d0d0d8c083e9e435f21ad8375c21a381686ae8c79c1087c3]) (by decide+kernel)
def stopd7_101:=stops 40 [0x30687f34119fbc5feb1ee583f50a442ba87f08c00919f85aa1d6af7c902353f0935fce2506250118019f8a3b2c026eea17f2dd2be80b28021a4fca2020b142950fe00b3227c2c51fbefc85fc5d4b277263009f99c82422630483392c9fc98d33d1f982cf7]
set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 344 4315 [0xd171971b4597d7e1ebf2552f0e1bbe76143e00e09d0dd8c467c9467c407e31bf1d0582525129375823a937edfa0ee8dfca6d10e094749091042eca4dd639f744a0eb1d529b8c4af19cd7bd467b90599f27584713c40908145a1501f8c6fe4162e897928343f21f9112c42f93da1b366b0161c5eb98c028736df8a1124239cc4f,0x486b4e1b166b252699520e0df9b6ffd114081e627a6aa8c161cdb7ecebcd09d422844f04df828c1253687c3090de70b01b30b12586c03e5ea1816e468b030196ef3b72539ac0f8fa98378c37f182ebb434144e08e201626d0716848d61ea13d116fdde76f293442e30dca6d0c55]) (by decide+kernel)
def stopd7_102:=stops 40 [0x1146051011c7a05c50d0cbfb060b9b3f4f760ba9666e85e111fb041112ff19822ecfea31f6e619fcc63eeef33f7de8a67e20a599e8578bf7cf8008cfe32ff317b7fd149ff60467fc0b22688e5d0fe03a33f1f15fe2857711b4fe30600b1f3fe5b7f]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 430 4328 [0x459c051c2df99aa779a0b9c235319280f82183eae40fc59bf0df70b04805062a26e31bf8c9605402f4b1905107c16b1c419ed4995bf0af887ca98c09568c462acddd6d7d1d44a7fcdf80a393572028e0deb044d93d50517bd0e6c58df880e57e6dbf6951113bcd2113c5f342242012dcdca0fa7059ee303f19ac40b038b9166b,0xac2a1e540e6f556148617bf3e0907c1f6301c0606319bd0d1051f86fc3483426985b407c973c3ebe41bfe08a748052e16fcfd53c8db6cea1476426045e0432a6f02ab8582aa8052e82ca0afa41f57454d604ab3adf9da8bc4dafaaa8795018972d2028e94d5c92e587d6c028e0dfb04519655051b841be6158b428051c02907c,0x2305025bc5886c44bae910a29a30d87c116a3038b4e1b1605042d1b4e106d166c23886b26c5a3631c5ce1b41dd0d885a0e45b29ba87c1607c5862a9c43ed66fc6319bd4d0c77c291c37e487c19160e8b0d81f942eae1be6925d30fb3873e9de2b7e2d15479d]) (by decide+kernel)
def stopd7_103:=stops 40 [0x1213f8452000cfc5953ff461a57e8025c11f6f69365179d1ffc12346f65fc2ed4083bd9fbbfca2ef0428ec756012f740a13f804349f944047629fd60a0aefcca01263fc50422bf051468d4528240a0a840242f4e631cc21c3472f8fe113f0453eef]
set_option maxHeartbeats 0 in
theorem stopl7_103:stopL7 stopd7_103:=stopg7 (stoph 315 1300 [0x910ec22ea20f8bdd4280e910dc88668c17507442f1b442b4608b9a7a213922118da20fa446bb655a2751b28e3a88364e3a213dd10471d18e060dbc588667a206de1b4881e8f0368582206de8440b3b0daf45833480d88f5020882e058204416f10c97e88445e9c4894413016314622442207a311b0440f08976c3eee12117889,0x111cc910dc88ae8d08744e9cc910bc053644773b447322359118c74de137ea2238443b03a82f110ac22751add1236221f9d425e6b446f088d615c4844082233875112ce97fa1d35907438b3a275110c88c635a19ab9ae8631117c222da31946bbad115dce74ce75108c204c644533b444f22258e98c26cbd111c24443221f]) (by decide+kernel)
def stopd7_104:=stops 40 [0xe6b48c9ff34920e674fe11000b2a7e7d63fd61655dd6c47f91d10807c5120d214fd1e09024087cfe0147f14d3dd005aa7b7df909fc22900067e2ca9ffa30d2bf4090a1f6f68df50ab4bff260469467e093f84f9463a58517ba009348030fe8025c21f1f96ea4804df]
set_option maxHeartbeats 0 in
theorem stopl7_104:stopL7 stopd7_104:=stopg7 (stoph 386 899 [0xd6ea3718912ec22dd11af5a237866896e424099f15c44b312e808894e1d44930ba895e0382895e075123c22559129c8506c1d101c1d039ea2519127c6d126c886608e0f34f44970892605123c6d10cc0e87122458433779db8222459d49121d182ee8a338d68906f41444f460a21b8e9dc884e0bd0deca9cc88fe447b0a31a5d,0x9fc089d67410e4c89ce489c644bb221f90b7c817e3d731d3d91d2d8c1fc5e8e2a7b452d2c9a8836956da872675137c226d9135ce8899e1992cf5134c7ba267938ef3b71d36022e69f192dde76e54ee44cb2263a41112adad10dcea2519125ded12fc2886ecf96d130ccee9ad127c897e44b7084da016e89121c8936d62cc1d04,0x162109d10e5c887640d3153f8b46c89d4e3a203c62743a28585118c23dd140c02228386319ab82089fe25d450b2283b9a13a812dd140c9c779db889fe25e30844fb085ba40cf093889ee8c4274753881960e744e722719031c333a8323deae89e644ef4ba1ace]) (by decide+kernel)
def stopd7_105:=stops 40 [0x26da0f1ade110027e911fbca2fe12e4fdf401210b8503fb46834ca8453a26d8501e34fe108a04af009fa4428812e80897d11ec400848b1fcc2ee3ba8847217b7243f5adcbfb01c84fa3ba7da0dc9f5e7e40442060bf]
set_option maxHeartbeats 0 in
theorem stopl7_105:stopL7 stopd7_105:=stopg7 (stoph 534 4419 [0xd57d58d6156254806a66d0d53c6346117a58aa0c811bd248058b82cbc4bb29a7a52555e1a247db226ae492eb3ad3354756d50b2f0fbd8428de14920a358759b6a607179d0e2b21010c64e245da00a7825d8c48398ae9c45da9c765d9a9da9a951cababeb2cd95444db9f3de6a468048694e33de2592510ab3acaf710e6950349,0x41db09a3a215c7828c0d02c1f8f020588107e2c3fa70523c8522c5be530163f96f9103f8492f3a40521d223d6f411028481051dc3a28e68551462051cc22f59b50e3702208e205d146b14a98a99f3de0828019b2b81441c5692842a029e074ad4cd440a4cd0066ced148d4954038cc0ae023bad728e24ed9a2ba19a8c0352552,0xe0e533b3188522c1c9e0bdd90e32631d198fcd8392c1ff105e1218482dd110bc50539c3fe0e821921c8e16982e829029a4e064bde1f97494521d208f78390c5ee8b12f18b2163b40c525c1c7e0bc15ae31923aed8ed1682f4c806a39dd458cd0fc8871824bd61f930b658524d208f5838ec5ee8bb15a5e1f996202da74848224,0x26304916207653b6da087fe49163f3e0ff348e8945b970abca5a6d08e084141241b318cd4606818c149b0291]) (by decide+kernel)
def stopd7_106:=stops 40 [0x7388fe611ba408cfc535770b55ec38ed22468feb177093b48af202cf691bc43f8460004cfdd5804ddd45a4020d3468b7c127f79f0881629fa4404415f0168aee015e1a68912015e5d6892e39bc7f088012f21743fb46ef40d34e6d2a114eef]
set_option maxHeartbeats 0 in
theorem stopl7_106:stopL7 stopd7_106:=stopg7 (stoph 471 4488 [0x8b460dff83473b31117a710fa3f6616d30a51a4527c28c40a4f842516c5b99a7bf9d3a9ca127bd0cd0847030583f5e3ff18e9850e677be42e568b0a1cc60bc90e3247476e468fd58397c1ff105e04ea18482c10ffa71d0c90e5b0b4c40ba5c2db89a52b2938192fb87e9c4562c83f3e0e571782742381c64b41ff08e16d58243,0x3d954ca7a4805755542c9a659065dbecaaaacea6d0aeac6a6c39bc6d2cab7de55dbdac8e8bbb1a5ec2a2620b302f0e3112fd87eec2dae14a73aac8859145a955e6dd4d0282511654579a02eeb68dfb1405dd8d8cf7c883e5e2228720b0bcbb1aa59107cbe4303e3f6e0e6b02085e7a810905a653345ba8bee86c821022500b1f,0x51229e0e884a8573058fe1add22d5a46a92bef44b1ca96a80a7a81074515bd392c49aa3341baa8ba1cfe13627abbabcaab910cc0c52ac1cf645f188107751d08e24f56352bf0ede6d28aa7de554607c31fbf073b81105e23d4083ca82d5a9aa7b549c4084704307b50e730bbb9a8db95556]) (by decide+kernel)
def stopd7_107:=stops 40 [0xc0828e96104ed029d031da20d653f841adf6810adbc71d7f7fb7bfb40c36361233f609a283e7d60808c08d67e13e518e96146ee126196880f288fe118176afc1145de196a11cf29cee090510126ea3088e75005152901a39cc0a20232f47617f]
set_option maxHeartbeats 0 in
theorem stopl7_107:stopL7 stopd7_107:=stopg7 (stoph 252 2431 [0xdb236391b0c088f91aecec446ced1afc6f0067c8d76132b482d46bb3b11abc235b811b8c48dc6241dd120f88d56362353bdd62f69fe87cda35590746b324e2046b32711abd188d5e11aac8d2e7611c46a3047102353811ea351811a8d18747e469f2102e234dbd00f469b08052bc68538b3c43e54627a528d2e04f091568424f,0x5fed1b1c231613b0e188dee46f308ed93cf68d86032308bb9246e727bb0c5d88a181da43b46ef08998427cad1bac8da646bf09959d8225646eb339be416bb19c50ecf64c8dce112727a37191b7c211b6d2d1b5d9e1ec78eb7c1ec30019f0ed0471da112300cf91b4c2ed1b3c8d9605021e02feb67b163a]) (by decide+kernel)
def stopd7_108:=stops 40 [0x69170512bd103d2055035515ec94169a345aa90268ab68a7a9fc230033f09704dbc4fd02ed03fd03bd1efe08a36fc0828e96104ed029d031d42103d3fa80d56de5aa8ab65fc230033f09704dbc4fd02ed03fd03bcbf826850fef]
set_option maxHeartbeats 0 in
theorem stopl7_108:stopL7 stopd7_108:=stopg7 (stoph 240 4542 [0x290b3b28fb038be1294d376090fe5937e5ca907539d87458397a734b65252a7bb77205e1c0c4c1d460eab3b0e9709e033e90768200c100e7684470e7612407ef5beed30010b2169d985b64389bfcb6ed031f844fc026e13272b290a889d9ffab5852354d58dbfff650f196846ecee315cb94c468c8cbffd3b9287899185edcbb,0x26522e9769c94ca44c5216760524f28226e76521e00a4e945356992a818983acc1d56760503c872d593600b3b989fec3a2cec3abc0702a4d36f90a87080b04039da019f0bb2551fd30a69804dc227ef63d0fe78533cffc44edea498fe3a51297953b0a41c22ec44dcaddcc64a65206]) (by decide+kernel)
def stopd7_109:=stops 40 [0x3df8043414e8bd612743f8460004cfc4fd03bd7f6c39a14eded7ad12753f8460010957e0b9ed1812c084a3f8460004cfc4fd03bd7f6c212dec23d6f863870b6f4cb47bf863853b7b7818efe8798ff0502e18e7cfa1b6bfbdf8440f15fdefc0128e8ff]
set_option maxHeartbeats 0 in
theorem stopl7_109:stopL7 stopd7_109:=stopg7 (stoph 345 1066 [0x16e30a6ba2b688a18780c5b762eed1fec6f29d6f8ad7fe8fee47f33b1c674fdac4ed3bc688836022e089f9ffa3e3bde6a3f791fac8fce47c71491bde6887638b64fc57ef351f8d19ef351f1c8fbe47db23eb91f4c38c647cf4fdac4ed408f96114108d477f0217fe227647c723e191efc8f760a47cffd1edcec238523643b98c,0xcc6b6240d9ffa40b9587ed0bae6a42185204cad20fc907617431f482b241b848335b2a8b24119201cec5cb9ac905eb6ed20ac904e2e6f240191fec81209c629e47ff1bd16c5387b360e1a4118768b9bc629e3c56bb1207c903610902e969026cf0f65c75d60f61a7099ac901e16e32405862b6bb14807240191ffcec99ac4086,0x7e6df66e361da42d904703962eca381f31029e9c4ef99ce331d81d2d7490a646bfe484f21f517b98539ca340fd97b7b946a42b9090a6484f4bcf05cf6906e769096cf4905e4e1d79830e3b16e72391851e2b4f517b5920fc83d19fcbd9c90760f40bc3697af832a8b4617ad8397a42385d20fc5cceb6240fbdf6994185d20ec5,0x4b486724318c3ac9217cce0cc47a20d]) (by decide+kernel)
def stopd7_110:=stops 40 [0x4cfdb601476ee7068f7e5c2408d8501b6bf8447bf00868ac02433b0fe11802c33f81d2fe12ea04556dbc4fd03bd1bfe5177d8c0dde0650cecbf8460004cfdb5813b6eef8ebfb0aaf6ffa3565fc23000267f812c0e6a39f4127f0a708bf]
set_option maxHeartbeats 0 in
theorem stopl7_110:stopL7 stopd7_110:=stopg7 (stoph 362 3131 [0x804dc75fe4913638231ff78e02c07964883243d9ffa44f9226c8deb489724498ff9c1d2e488f1797ad691163feb074e3a75f60da4439220c239dd168bc7690fe487b081742f4e07503521dc2dde48730755921bd5034811c2dde14db0755908bb8d609ed93b4f485304aaa7f484f04ea8bc3a4359080f3834e07cb2508bd40cb,0xcd9787f43813072f48c3080662de213f6e11cf7ec787b5e36913ef4420178f6ac786e489b24599208b917a45f848bb245b8bd229c916613da701787444333e7441f1ed18bfd8221922bc9fea4558d8178712f48a757e7a16434f178ba423b7f96c0bd228cecf67c911e472727b3817bb3b030a44f8e09c7fe636070e4887243f,0xc0a7191ccc8dee51e0cc40ba17a703a79a409616f30a6f91cbc8de64e3a7b6e48e753ed472b211427278ec4e8bc05e1c4479ea01f8e12d2ede745e366d0b33b7b09238d19ea19b900ecea46f9236c786e380b1e0f8e11c6c063287246b9234d18ab768feb9233c91960e9b24618d891ce99a343910ac5fec110c918e4f39c67a,0x3a7b7648ef2048f77a1d17923cc91dee77459ad239c912e48eb17ba2d57e1d222d1f1884be31074eb4813]) (by decide+kernel)
def stopd7_111:=stops 40 [0x6468fee3bebfbfd93f9feffa084dd7f08d07e27ec0bb607fb03bca36f7e758823e81264e8c3409b785da07f944ffc91efc2357f09f47f758823e81265fc230033f09704dbc4fd03bc7fe028dbd7b53fdc6be19b81b7c0da1338ff0428e10fbf]
set_option maxHeartbeats 0 in
theorem stopl7_111:stopL7 stopd7_111:=stopg7 (stoph 378 4670 [0xa84bc53822fe8ff38042c2966eb511f77a9828361f0e09a15f8b18e5b3d1fe315f8a57ba5508f99399136bf8c0e2f3c6d89d7a24deeb50104fefad729bc09a2f7e6c17366ba2d3743e1f2ff6093694f40545e600ddfda5e217cef8d0d9beb5d0e052fd68b0fbf3656b6892a015d910298539c223161d42d3ddd9ed228fa1b8f9,0x8c40ae053acadd888f08a6510b251725b94514cbea6989f12d2bf28e5b0ca49c13bdbd1ff77da918d905a5acdc9f6a7ade21a82a18ff983afc076184599e11c37a13fe908d1075f921491722532a46c141bf53974b59e72d3b50e32daf47fbc852edd6a847fc2910cc1ba5b1e06d3822fe8ff5a3c52ddd6a23f698f8cf41473b,0x120a31064d262067214fb108d098697cb16502ea9517bd803fd93478818c853dc41b53c976dced4257234403bb3183723507b749a2c40be114f3106d25db181ea303c02632942a16e46852aaaae85eee8150f8b526874a9290b2b92687102d8453bc5216046]) (by decide+kernel)
def stopd7_112:=stops 40 [0x33e83d2846e82ce9bc4fc233fe814e7f20495a9fc005da7ec03f8460067e12e09b7b613f0bb67efdeeff60176dbdf6c8124aa7f0ff009f8888fe68bf7bf84507f8067e2229ffa30d33f0975de1fe176cfd7bd184c7f8208c6c1fe1decfdf7de2ff18ef04176ff]
set_option maxHeartbeats 0 in
theorem stopl7_112:stopL7 stopd7_112:=stopg7 (stoph 264 4678 [0xe1dc471088f125dc31c8f499b092de4e208f49834624cf9266c24c7b7e684703a4c5b85443b671e92e61496b24b39257c05f6495b009b8499724c9925dc931e4d9b6934a3ec93160498724c1925bc9306492726edb9da5eae292f029968f497f092f6205747a493849777a05125cc92de4e1a5256262310039396b3440a75824,0xf100d3924e989a5dc2a256ee3127bc9c49eb0c704b19dc35279d1e939623c1278c93be49c7093b649d711e1b49d324d39265c24e7849c30930e49cb24e3a3e525fc849c32499b240936d4d5b68b526fc937649b724d981965266277f1325880ac935e14ff478917a4d59269c24d19266c5a2d49cb41a1c81ac2a06423761029f,0xf5276c933e66853351616cf47f7db6a88469ba31549f7249f36fa88d547f6c1d963150c3b1c08470de85eeeaefa876394624e183718817438b87ef]) (by decide+kernel)
def stopd7_113:=stops 40 [0x2e611b78baa06ca1d4a1d9afe109fc6608b8265ed846d9fbedea33f7db9867efbb98cfdf77799fbef4533f10557af9f00df845fea23fb985fdfee62feffa293ff461a08cfce055f14f47f7ac85524083f57f19f6f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_113:stopL7 stopd7_113:=stopg7 (stoph 626 4734 [0xc4da6f8db550d81c651e0bdfdd6a25bfe1ff91f9a526ae7df1ff91f98754c0a8589a6a120b0df429d605611c8ff404a458cf6414c74828c419353881dc8530c4cb4120717cbcaca05d77545ea605ec9a8c40e6052fc4c34480c84ee70d401c5c10f2d934f84d0c4cb57a40ae1562f45686c65b4526e1076780526cfd4c32dca9,0x51b144d42436f6453b3fc8ef1bd1ad63c1405129940beca5013720ac64ba920a31064c3e200321517140d0485c5e7736452093a96aa03ba67cd82c652e45f0e05ec986c3ffe0544c4fb4484c2c79a2223b1aee28d401e6307146a0f6af26170ffd8150f13ed4241e66053632930087814d8ca4d18803330807a62235295457dd,0xa6c017da414880fd916ddc6da710dcf5098bc401e054ac53b4489c0a600fda7f029b22f97102d007ed85d2849eaa1aaaf98cb4e19b96ae9b078ca7c8be3c40b43cb80c4c5697fe93573859f7c262b10059ffa1527140d42446f4778c8548c50b55a004dc2047fe86777156ae09b86a33fa4e28c8f07186a0422f8b0296c5b2a1,0x8f531862a9c361b195594620c98ec403642a6e2c9a848cced1644c72e46d3906efabb236cd94a529591489ba96aa2a67cd85c654e0be6c43b43cb81c4c6e201721533154d56245e3236a90cf51138e35712dd157485448463ad38a6e9aba4c66201302a5e2a5a848ad265466605368c0f46c2632a3014da3050199bd010f9fc0,0x67af3f7fee70d401cdd79d3f1d977adf429fe13f0f8da11c0fe96ad10877188e06d1e06c38cd78b809b8775147d1a865768ba5362319598991c404e2953354e660d102a4610923e47446c3e32af493218808d18e13795440904c7e201f170d083ac2]) (by decide+kernel)
def stopd7_114:=stops 40 [0x162c175606c9825c20449f3f6831422025c3657f2930088007a53fe871fc22002374ffa1433b8fef7e117f002ce9ff418692650d1d10b50d0d7f004fdf5ec19f8b98265eeb8313dd8162c175619bb0e7589eac2ef606cb02259fb00410fef]
set_option maxHeartbeats 0 in
theorem stopl7_114:stopL7 stopd7_114:=stopg7 (stoph 401 4782 [0xe59290a91a8938f126817964cb6203729412eaa3f366a036097d5a304995c406630da8842c478092a3e63c0d8efdcd46e5bf19e6cb42d8fccdb1e06c9effec689b751d6ca8ed8f405f64c04dc9c412d4fe6ea69373747c7c824070e92fa72973f9017bd18f1543170d105653f265316cd0778d25f850ee927e747805f6937524,0xc0b411c1647cb2de846c6381dae1061da60c44102208e7b411c50a14b28e20c8d1c70039d1881f66f259cc51822038223e30441b109348424d1471076984a312b00ebd0546073416a8c466b490551c97a0840747b18bd32da0663476091eba702e470163a2f0cfe3182227ff2240e82d4d305e5932f880ed22a8628d57d63d4a,0x67d375386e60a12594d5c88db0f416d835992261d05b8c4527e44994044da04fc22a032fa9c41883b6]) (by decide+kernel)
def stopd7_115:=stops 40 [0xe4bf84697eb027d3b8447bf00868ff11f48b7f4786791fdeff92fe11a9f84fa2c11f4efc93f5879a9ddefc22fef7e013a21a5fd22de9629d1a8d0824c82d3a2c3a257f7bfe4bfbdf846afefee13ebfbfbac0935fda0c508bf]
set_option maxHeartbeats 0 in
theorem stopl7_115:stopL7 stopd7_115:=stopg7 (stoph 357 4820 [0x21ace6f160826b42971e0e9746155714a9a30447fc1dde05a4b9f14a993a12e6c2aa6102211fb06c124b970470553c972610e808fb83bac092e3c1dd64805bc8154b0b0d81f047cc02de05a42101c4587a25c592e1c97064b7f0a32d8834b7b25bb88f0edf02d0cc3d8f12dcc25b792dac6d5e1af4b670d159c7a5b1a432dca9,0x841a5ef90073bd82042da5ed9072d386f1cf8c0d6b137a399472d81c127105b10d00c6ad9c715b41a08e2b6838d4b39a78e5b471cb61a12770026e0d892efc97ae124bbf0812f4ca312efc979e4bcb06f4bc7093992f0d18ffc3bcc092efc97764bb706f4bb30850549c4baf25d597ff4e6b13e8525d393e972e125cf85626f4,0x26ada0907db36c60716f1c0c1b782779c2f41f3669add618414e0eeb025f38458ada065cb4be302198ad8133]) (by decide+kernel)
def stopd7_116:=stops 40 [0x1edf92ee11a13e8de2b50d14a27fe413e8fdedc22eef6e013a21a5dd22cec2e9d32855a9d2e9813a553a4d3a45082d22ad77088f7e010d1feb122df1561ffa30d3185d855acc0c20b28dddedf92eef6e11abbf258bf]
set_option maxHeartbeats 0 in
theorem stopl7_116:stopL7 stopd7_116:=stopg7 (stoph 562 957 [0x3e97e642f6c3e6d24ccea35985125c89264bff1b492f1e8b9302c6cec1c5e7c4e0eda6018da4958caa50f44bff098164082da0d301c97a416603e2abe4c0302d07a92ffc02c3a18e5b2957025fd99c3fe905790897eef442938ad887188d45a2ab6b7a4097e6d45a25f7bd960dbc112bc1e1da312fac1f1583e184156228488b,0x6f3c831e3fb9a7a4739826f08e5bcd6a32352ce6986e3636a130cc24958a95142d3e589137dd6985ef6658d4f48e5b87eee382cd9bf63130ac70161010d18984e3c8b07d308c1840f64c1f260d88a1222cd9ce8421f449b2741077a35305c9e28c1d66c038b78e0bd671c416e8f438cf69248b84361f4982616981e4bef24898,0xfc3a757e05a5a180e81b61b13bd4c6321bd5aad94b184f481fc98be1316db1b410f8248b82381f976f4c57248984c537a8d627382ce8fc032c1b652be2de2627843fe87c1465b0d14ad80f96ece7b5fa0f89266362353bdd69896f6658d4f08e24c4726218afc3b79e89128c893e130fc24978d99fe69e31c0c1b7a61d83b071,0x4c9b463a2ad64c9702d7a2108a578c452ce11324c3a1e9e83a1b169323c97ce4b8f01c411c743904c8f08bf50a176c4446a4d15670ce29319dea645b526cbb7898ce4b526898aef4103e25f9b5cbb7a633849010c0990e1320c98fe4c3b0a362b7a263d9263b82d8867a41064c732637931ad181f156326198169319d19e8930,0xf50a431c57]) (by decide+kernel)
def stopd7_117:=stops 40 [0x3fe8a4ffd1868233f7df78bf8a7a3fbd640fd4fec3eae4562cfd87c8a158affd3a3bb04008688176c60c6216156b12c5411a852cfd827fe8a08d34cfd88510a4a27f08de48fc223db804344e8c34ce9b6456b035d413e68a50ff7]
set_option maxHeartbeats 0 in
theorem stopl7_117:stopL7 stopd7_117:=stopg7 (stoph 372 954 [0xa62de973610805a60781246c25f99237191e2d336d1897de14cd720e84299a62de972e10867ea66b912bc2c0da0b69c29530a6699333c97a416e0f47d3de9996518998e1330c51c14cbf265d932dd18e8ab78638773e04cb3026579d42655841329cea46c1d4ca30b4c9f03a843e907dd103a1b743e27178b4c9725f392e4d22,0xf3a9248c1ed2eac25de0741039357bd20bb63ed1313c25be159ea257836ea5f5abe999e4c9b260392e8c268184a54d9fb5330d83a1ebe999e4c9325fd92e7c933fc2b3f6a0f4105247d1e84cfb267b863899e604cef0267580547a04ce7091b23c5a6719247c25fb9335c8da10a2559129c895e0dd7ca54c8da66fa3ca52c99,0x269581463a6c5e133ac0cc4caf3be98be4c17097b6e9da33a4d27269185347caebe9a36143aae14c5b25d986be933fc92cec246c2391e2d343c9c4c5708976296f0268b882ec47a4939328c98268c4927047a6559314d18418642010c12ebd189a26169a1e49231359882fc99ce499b64d0b09a0e3a3f24c]) (by decide+kernel)
def stopd7_118:=stops 40 [0x418a751a457a311af6110005aa7f15e188c7f08800eb51dbdf8440f15fc017e1c6d13a84038fa7d1fd8302ed8162c175606ca8a044b0a4c223f17540d92ff518fb730cfe632f33b7de8a67e20a519e8628bf00118fd447f7307f9498fb]
set_option maxHeartbeats 0 in
theorem stopl7_118:stopL7 stopd7_118:=stopg7 (stoph 544 4888 [0xaaab518813a9c4d3302132dc493aa8cf526afbde9ab64c8326abbcaea6a98169a9e4d4b080a36370a6a3849a861b6a6a934fde9047934ec9a6e4d33084d2b268d819ae7449b401ced78a6beffa3b6d34bc3bd68c44116100860aab18757e162d0836330410e4cf308773e7491540af60aea67c05baa303c626778044cb3227da,0xd2f0ecdbd4fcb7aaa88411c209b26a980430575104f7a6438588b08e1b1f81104b926659d4c8326b984d4f03313543c595579f05814aa6a58cf95aba0849a8e04998e90c4a310275389a860426618929537a6958108363b09a76066265f9d929512543c535bcce9ad614d672bafa68d910499269b932ed2a6a35f43bd64d630a,0x7e4dab26d39368c252ee01bf08072ac9fab01bf26cf95d5ac78e5783c1c3ff0f032b04856ce9b368fb7cdab04400e9818c40a7abcfe3c5a6cb8ac682645846c0da6c19ef6a6c9a30da6bf8828c28b7a9a8849a5e4d7b57f9cd8ef5935dc50fe4d8f478db4d8b1e904f841b0418c49b0e669b064d7f065b4d7b26bb97bdfc6074,0x49b6e037670cd024b14db326d7b5c318e2e62e8c70306dd36bc22dc18c96099f9ec750a8f14221142852c238831238e060831829e47ccfcb7398a3044074ea3c128e1b6d463b91e0e59843c2c037e0137021b011403]) (by decide+kernel)
def stopd7_119:=stops 40 [0x1d669d6286f291627bd6089f92888b11fcaa4227fd5e3ab47558fe1fa113f45d0ea941b520fd379476500fdea747f60cbd3dd8162c175619bb0e7589eac2ef606ca92044b1e0447ee98046de1b28766913f8440029a9ff528fef761103c57b0016abb]
set_option maxHeartbeats 0 in
theorem stopl7_119:stopL7 stopd7_119:=stopg7 (stoph 400 963 [0x60a04c7c5e8f2fb308506e3126d3820d721c99379c9bc61def4647a44d326ef9376c9baee6252f64dd30ab99246c9b9e136fd2c1372d2cd71a855cc26dd84fc126cf92c9d19e8701e8f1012ca5dbd1b361c059219f90208525d8c56f1d10473d8290911e2031426e3a3c44dc30cb38e26df8044dbb0cb8f8c10d47a71060c8ea,0x103d333e37271b938cc9c5e4e2b0ba713855ec93964e2309b8e971e270d9384c9bee4df346270f84361eccd25a70d921c99d4e1708a163e37086f8b6a7099379da1349628ce64e0f2ba1a9c164e076aad1173c082586eee4e0306f2614dff5d0d4dfb17dd82582af64dc326d38137dc9bc6969b564df308ef795a6f78b1da9bd,0x1b58e2bf34f9611c4e6b2733b9a73184e5f676d074d8fe9396c1363844844e572729b989f6f48e27a11570f6089c9e4e237189c9e1bf41970cc4d712ba72584e4746078d9d08e2b7fa900ab9ec124703c31092703e6259f1889b0c268e1390c8835c09c860bf100e0a26bf09582b102fd5829c7e49fa56e8ad029c76e64d76]) (by decide+kernel)
def stopd7_120:=stops 40 [0x46d8351a4214ebb211beb94689ed0cacff79f11b0888b520116683034c83b0881752341b28fd8205da30793c291468dad11b5172d20e517249e41ba3449a4f06d53adc4128fe29e4113729146254835425142af2add6af7]
set_option maxHeartbeats 0 in
theorem stopl7_120:stopL7 stopd7_120:=stopg7 (stoph 354 3914 [0xf20d710658072c3bde15a75184e9f274dbd5cc1118e08227a50f8518220382058943604e9324e83268785285c08a0618e2964d9620db5bc055fc91b13a5c1b6fd3a3c22277989e9d264e8f0213f8efd3a2c0a5704e870ea0cd8177ee9b4e7f734f4e83273f86fc4e7b2ba73b849cb64e7309cde022703a09426241d0108e7b74,0x9d9e03b7feaa6d3b3c1d0e4c9d11081eff588da027840a7f7e833e144d71b03a7659df75e74ecb20039bf4ec733031f276193afc03960e3ff5968815593aec83d3aec33fd3adc907ce4d14eb3018f93abdad3449d569fe29d560f4da7268b925ec106383c7c03964fc4ea7271981c1097e41964fca60c88e5c9b4e01cb10658b,0x87460382091c635c6071247180e092712777847cb0106f8414eeb0826fa441c647cb1077820e3041d620e32773a3d088f10843a3021041d613b8c274b84edf7b8276f9379ddf94735a6f19383b3e4213f125fd1e276d93b5c71c49770ea26d90a0c9da64]) (by decide+kernel)
def stopd7_121:=stops 40 [0x1344b8421a3499a9082907e8b9e8b9a5c20f51a2d72e041a9daa3b4c7f275089fa478ed11fce84227fd9e3b347658fe45e113f5b30ec9222f20d4767022fec74fef6e613f7bd15d11fbcf8f8844ffb143a48ec31d823afc75e8fe236176bf]
set_option maxHeartbeats 0 in
theorem stopl7_121:stopL7 stopd7_121:=stopg7 (stoph 356 2108 [0xeba7b0411cdfe11c574e8038cd7467c6226e3084f03090858447a78195936f908bfb70502b158a13eac115c9dfe49fa1582277d8964db6103c4ea8c1e6adc9b4c488f7a4f78480d94711ef10e9c8366035670635e4047ee13bdc0ad2779927ac3b847ee0e668c710ee11c40121923891b08e4947109389273d1235a427c4088f,0x270e79adf921fe5f9e4f270a03430799b384cb8c840cac9e462fcb278fa7f8a78f83d1fac37c90f2b00f593f49e36660df101c10a7c83fc8fd60843c03d620ff11cd93f0842c5f9373883fc03d6567bb44f17278986fd02ade243cd2113c2fc5627c0e08f44f0f236088f4f0f0dfa0db9d199ae2574f0b09e0e8c0f273b18adf,0xdb7f5fa79b83baea79b921439093c839b3d10ef7facda029840a7a0dd837df81d3ccce8021614f331fffabf032b279793cac03d60f4f]) (by decide+kernel)
def stopd7_122:=stops 40 [0x2a1044dc2c5096509bd22ed0a6510ad02a50ebcf730113f26f075e3f844eca5d22e513ed13e4fb98113f29709f613e47f089e844a090a111a45ba054a150a213a147a199a260a0b69fa28227e2420282a50a84050b6a7fed708bf]
set_option maxHeartbeats 0 in
theorem stopl7_122:stopL7 stopd7_122:=stopg7 (stoph 589 2147 [0x5702b8c0f31b717f58770be2b1038184f5f57d3d6c9eae1002ae457d3d4c8028727a78d5bc11c569e964ef306c8e31b3187b8bf9c552e03032015602ae4ee00f9abe27a382fd7154993d0c2b4d1b25118afa18d0c05a279d8c09a909e7e8c774f3b267f900e591f219083a2fd302958029e568752b1732508380ed844079ee9c,0x4fa72691877044fa357cf93c09f3e0bfbc9f364ac4f97251581e15a57c0f91c0ac2fd7084f9357d0050e4f8f462b4f8b277b843b3202f8f92c70a62a9b018184053c1716041fc2bcc27c393e0d5f13dfc7c8e569ef62a9327bb957d21fc4f7301415a43af0ae3be958842f84f6f57d3dace881fd3d9c6ae6336b255f127b1801,0x19c7a5a7e18638833d2715f5c74a39cca388315f5ccf68e2ba28e213efccc0402432f527df938b98208e0a0cf41fae9c5ac430d74e259f188052ba749a564a37251990edc83e532118dd845fe60a13c5096427d384f9727c593ddc9ece13d2c9f764fb70a4f5957c23f2733462693928bc5fa20d15a7d993ebc0803e64fab15f,0xc6fc10dbc23bac361ff128fc2333d633b9fe627a7ef8f78cd38ef3b78c52f3ee86c63885980446571734f969c112bf3fcd3f6c27eb8053c0e9b1fc38ac137584102bdc27e983989e11c56fcfba2ae1ed24fcb462369389f9e3de9f9642a319aba06dc2de0ba02ae7b05251da314b408cf006a02430284fc30a67493f1c280243,0x58948e014229d914ac24fdf3314a4314714bb799f3f506ff6a420b1bf789fce4fe3093de8]) (by decide+kernel)
def stopd7_123:=stops 40 [0x27ca3f4d763eac3258ffaabc612ced35c9ebc0064a3f8c80cf6044b04858446c8b76054b0a85884ec28f6199b13054005b59ec610a0896090a05054b0a8502909d851e8142dac7e119f74c02305d48006ca1028088a1d49003b344608bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_123:stopL7 stopd7_123:=stopg7 (stoph 663 1916 [0x279f8501b428d1293c9fe608f13f8ca02e4fc727dba313fbc9c41f31921c18239df89a5e4a4b27f5863852a9f89d272146fa83e5f228e20855b18a0264a01e500b2803a31280193ffc8407cb60f95c9ff64a3122166a7fba17687a07d38dfa70f95c2018c2fd390bb525cc4dde211703186e312721b6a7f98439727f793fad28,0x2e2ab728219d561e94a62713108fbab68e840d8191c08ee05eb1aae33df674a07e6603e6774fd279d9358c140791f3f8140ec8c04c0a5600a7958ea5ebbe0fe082e4e1e0415abbbeac053ca06e43f8471062b128c56ee07c62819940bcd1c49c74647893f9c9f9e3e6723e637bd40aca04e5023280f8460160489bcc42364fbb,0x55b9d4f7715f507f03f8283d89c3c0ad5d21e58571df4ad41dd5f08b328398662b83fba9ece357f19bf8506f57c7541ac00ab87756009e506718e18c0ac9dcbe2b1418d5f0817282f9416c33570055c1e009e23f5057282990050e504f1abd815c0f569e96504b1b278c6fc02ae30ff18138aaec06060156abe00f99dd411c60,0xd328679432ca18e66a1864a5721e1942fce8a17650b707a859807cd5f4fa726b5942bc2855abe3b827d161d50a70605e50a307ab13e5c94be2be94ae84da7d061d561e602e1df509f284d88fd0050e50972b8eab4f8b284990f3c80e63e871c2d87f2abf01818319c029e055d423d5f43c3762d1fd422ca10e3e832b5083079,0xf7243db5b12879943bcaf358f023300cec2ff50eb3bebcb694de46f1ef407ec07d1e66af01f70059646b164e21d4a1ce50e33ba533843d720ed836531ac38ce1c6396415618111c927ac1389850d7285785424c3aa0ce56a096770bf284f1425843aa1be1436c8afab7714d6f25319435c87a641d31ac18c71c5faaffbeae3f5,0x47105f28e2ba742843f35b518ee1ac784d78b34a25e1512b08a885843ef5b128939448c85fea23e77358b3b9af4e253b9288dad80fd909d3e9723e93288b909444ca21e770233021f5a304b6014b95d387d260510b0243e7028839440c012d9d50ff0ee21efada8c778c4287d850]) (by decide+kernel)
def stopd7_124:=stops 40 [0xedd482947e15ecddf4e21acdcb0d93f6db3b65867b519bbd7886a7e5869799e93f0b1648612ca80137b23122ed8532c42b6054b0ebd5b980b150026f4462fcc5446e856830152c3af47f04ec2976442b22e58532c4fb627caa60b6b3b2972009f6bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_124:stopL7 stopd7_124:=stopg7 (stoph 664 402 [0x8af3d17419aba8ab8774a2a67456efa1fb85714fdbeffa20aba07f74409a8104a7b02b84703c7749f861453c9c514b09ac984aea27628e210607e010d451c238d40853b18a286670f0e310822aa32b88684258d513f24715c3105f68e2ba13d688289da31dc513708693efc92d7d03593460ab8a26603e51e8251c4084703c3,0xa336501a2b75465ca326515306d463ca316518728c1945fc844e360457501aa2f6cf909583ccc3fa8bb945cc0add945bc1f2ea8b58b78227ed1459d9f15c1fdd42fbf4fcb08a0e18c66ae0828b180f4f3a872e4a8321fd9079c15638c0687a180f4b2b76312f780fbd094fe28e06a2a61d0590918056dc921dd9457ca2b6f7c6,0x73c28e594268add0da54983fea31e33e95163e7b01e60a67558add93f7ca3761471d9f3de3315d462c28e195baa37e41e70a3764a8f2146bc61b51b2b8d67c672631cf251870e938f884bc103e5727bd27bc2bc1146dd9f7525ed51b306d46bc6b365183499f10b6955380c14caeac0aa3562589469ca34612d68aea2fe519f0,0x528f381457c7bd0cd08470305842763ff18e8a3c60f577bc412a6c0a1df9456d18cd4606818c15c302b7e0f533a29100def00d02c2137087fe03e9b08162041f8b0ff182b7e0cfba80fa8df851b328d595ea32e516b1391884ccb3eea1dd9bf51df28ed9254580f435aa3ae56425633e37e08a76452b1ef425ed51d32ba8c994,0x1471060a90387751e955e1107583d6cac1205214aa308214f3be10a1810eecdf8a3f60f86a3e61629d1480c2108e060b0852c318ea8ff84515f1ff128f7bde812a9c24aa328c480e30572c8571ca2b6128f59d40681610a39251fb273df11c0d5c41fed51f7270305710840b0850ca310ae3947cc0fea3de51eb73a7]) (by decide+kernel)
def stopd7_125:=stops 40 [0x4e29ff71a5e9c29fa5c8446e1b24c02251fbd785fa7e48e978dba762e2868e885a8686840a111f97a9fec07951c60f76b4232093063946858506347fb00db67eeb430087cee222bfe8d26aa7709088f6fa3470a88027f888a3008800b02bf]
set_option maxHeartbeats 0 in
theorem stopl7_125:stopL7 stopd7_125:=stopg7 (stoph 307 982 [0x6b4235b9143c6c9625ed02919948bca0364dd324d788d2c2bb61568bf15df29158577c0a44e15df02911929099487ca4368f1485ca4265033280b96f2d4ee326e592aec207cd824f3b5a8178de5a9dc6359b03a7fd8440a5181c3609290793fdc2b9e420574c2bae15d30ae9bd049cb47a0ee3ca41618e1b4ab34890e8c205d9,0x77f4fa8c1b4242057cc0af79487ca43611b42d465b4938815ef46290d852430a42e8c41c49e70a05604ddf24dfb556a13b6c2dd3a3f24f383b8f250272146291f948ec1f4ddb2607926ec93564e7309c9c42a6b7520b2811948dd189bae49b70ef2d4cfb099ee4ed7260783e4b8cf65316278329159489ca03e1042e8936608e,0x9c06b695ae37930a37371ad78778f04dff2569933f658ee9bf616959e30630ee9bee4acb26f193f525b10ab9495c31c4df32563877bc5fa92989d2c511651e29279492c9b1e4b4b29238777c9bde4d8f25a592b0c5026413f38774c8447a6f5ada55f8]) (by decide+kernel)
def stopd7_126:=stops 37 [0xef71dea3bcc7788eef1dda06870c69dd61fde303bd4c0bd59fbc603cac78c1b775a1831d320a9831cb1d0b0a980c6b3fee94ee0ad3b9d0d7d138c2218058a0a5422180baa3f7af2f34ffb952f61d4ed86d3d27108af]
set_option maxHeartbeats 0 in
theorem stopl7_126:stopL7 stopd7_126:=stopg7 (stoph 316 3436 [0xf7a6e3111e0938295f6e65a213c0c24216111e9c3e4af3267e9b1d4e1b257790e4cdfa0ff83b9300bd949ec8a3645170293b9385c95d6450b0888c6005ec771e527321c79384c95ce4de777e31c44072937949ac2d499c77163de9c1e1695c645cf7a22e183b8b001058763c1382c2d2b7c3ba70385a56d8f7a931ada92fa477,0x618e297cbb4856d6f10b098502728199405c6e31482c02f64e2f258b9294b9365c94a4c11c96a50e14a0ca046502f293d93802f6525b29298f44e4f271592c4c9c46c05eca03e0d8293d949bc9c44b129694a3ca51655da9c4e4b0f730d15ff09c86441ae1607280d94a1c2c0e1495c29418581ca4fe15fb47847a57fa3124f0,0xb010440881b704e8867b08e7337a710073a30de233d3895c5182843a045a35c624b23094a9ca52e8f049fe64a5465293295994abca5564a3c36a4163ea7010585a5858f7a71b92c7ca54e1629518ee3ca416502b4601059294f94a6c9c664d970a58d92c1c0a4e]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++(stopd7_1++stopd7_2))++((stopd7_3++stopd7_4)++(stopd7_5++stopd7_6)))++(((stopd7_7++stopd7_8)++(stopd7_9++stopd7_10))++((stopd7_11++stopd7_12)++(stopd7_13++stopd7_14))))++((((stopd7_15++stopd7_16)++(stopd7_17++stopd7_18))++((stopd7_19++stopd7_20)++(stopd7_21++stopd7_22)))++(((stopd7_23++stopd7_24)++(stopd7_25++stopd7_26))++((stopd7_27++stopd7_28)++(stopd7_29++stopd7_30)))))++(((((stopd7_31++stopd7_32)++(stopd7_33++stopd7_34))++((stopd7_35++stopd7_36)++(stopd7_37++stopd7_38)))++(((stopd7_39++stopd7_40)++(stopd7_41++stopd7_42))++((stopd7_43++stopd7_44)++(stopd7_45++stopd7_46))))++((((stopd7_47++stopd7_48)++(stopd7_49++stopd7_50))++((stopd7_51++stopd7_52)++(stopd7_53++stopd7_54)))++(((stopd7_55++stopd7_56)++(stopd7_57++stopd7_58))++((stopd7_59++stopd7_60)++(stopd7_61++stopd7_62))))))++((((((stopd7_63++stopd7_64)++(stopd7_65++stopd7_66))++((stopd7_67++stopd7_68)++(stopd7_69++stopd7_70)))++(((stopd7_71++stopd7_72)++(stopd7_73++stopd7_74))++((stopd7_75++stopd7_76)++(stopd7_77++stopd7_78))))++((((stopd7_79++stopd7_80)++(stopd7_81++stopd7_82))++((stopd7_83++stopd7_84)++(stopd7_85++stopd7_86)))++(((stopd7_87++stopd7_88)++(stopd7_89++stopd7_90))++((stopd7_91++stopd7_92)++(stopd7_93++stopd7_94)))))++(((((stopd7_95++stopd7_96)++(stopd7_97++stopd7_98))++((stopd7_99++stopd7_100)++(stopd7_101++stopd7_102)))++(((stopd7_103++stopd7_104)++(stopd7_105++stopd7_106))++((stopd7_107++stopd7_108)++(stopd7_109++stopd7_110))))++((((stopd7_111++stopd7_112)++(stopd7_113++stopd7_114))++((stopd7_115++stopd7_116)++(stopd7_117++stopd7_118)))++(((stopd7_119++stopd7_120)++(stopd7_121++stopd7_122))++((stopd7_123++stopd7_124)++(stopd7_125++stopd7_126)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA (LA stopl7_3 stopl7_4) (LA stopl7_5 stopl7_6))) (LA (LA (LA stopl7_7 stopl7_8) (LA stopl7_9 stopl7_10)) (LA (LA stopl7_11 stopl7_12) (LA stopl7_13 stopl7_14)))) (LA (LA (LA (LA stopl7_15 stopl7_16) (LA stopl7_17 stopl7_18)) (LA (LA stopl7_19 stopl7_20) (LA stopl7_21 stopl7_22))) (LA (LA (LA stopl7_23 stopl7_24) (LA stopl7_25 stopl7_26)) (LA (LA stopl7_27 stopl7_28) (LA stopl7_29 stopl7_30))))) (LA (LA (LA (LA (LA stopl7_31 stopl7_32) (LA stopl7_33 stopl7_34)) (LA (LA stopl7_35 stopl7_36) (LA stopl7_37 stopl7_38))) (LA (LA (LA stopl7_39 stopl7_40) (LA stopl7_41 stopl7_42)) (LA (LA stopl7_43 stopl7_44) (LA stopl7_45 stopl7_46)))) (LA (LA (LA (LA stopl7_47 stopl7_48) (LA stopl7_49 stopl7_50)) (LA (LA stopl7_51 stopl7_52) (LA stopl7_53 stopl7_54))) (LA (LA (LA stopl7_55 stopl7_56) (LA stopl7_57 stopl7_58)) (LA (LA stopl7_59 stopl7_60) (LA stopl7_61 stopl7_62)))))) (LA (LA (LA (LA (LA (LA stopl7_63 stopl7_64) (LA stopl7_65 stopl7_66)) (LA (LA stopl7_67 stopl7_68) (LA stopl7_69 stopl7_70))) (LA (LA (LA stopl7_71 stopl7_72) (LA stopl7_73 stopl7_74)) (LA (LA stopl7_75 stopl7_76) (LA stopl7_77 stopl7_78)))) (LA (LA (LA (LA stopl7_79 stopl7_80) (LA stopl7_81 stopl7_82)) (LA (LA stopl7_83 stopl7_84) (LA stopl7_85 stopl7_86))) (LA (LA (LA stopl7_87 stopl7_88) (LA stopl7_89 stopl7_90)) (LA (LA stopl7_91 stopl7_92) (LA stopl7_93 stopl7_94))))) (LA (LA (LA (LA (LA stopl7_95 stopl7_96) (LA stopl7_97 stopl7_98)) (LA (LA stopl7_99 stopl7_100) (LA stopl7_101 stopl7_102))) (LA (LA (LA stopl7_103 stopl7_104) (LA stopl7_105 stopl7_106)) (LA (LA stopl7_107 stopl7_108) (LA stopl7_109 stopl7_110)))) (LA (LA (LA (LA stopl7_111 stopl7_112) (LA stopl7_113 stopl7_114)) (LA (LA stopl7_115 stopl7_116) (LA stopl7_117 stopl7_118))) (LA (LA (LA stopl7_119 stopl7_120) (LA stopl7_121 stopl7_122)) (LA (LA stopl7_123 stopl7_124) (LA stopl7_125 stopl7_126)))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 40 [0xd88691221440974048591d20c43cbfa64248f97bc84b882fa6ea0574097810300db5fc223df804d88691221440974048591d20c43cbfa64244d9f2f6886081c09483737f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1119 369 [0xc4211ae9c5273998e2245e31084211afee502e48a49631c4208e2108d7cf52262905c908e7304098c735e5d49298a5305c4c239cc06424e39ae297959e2e984735c97489f4239cd2735e5c7dc5088b548cc198c97f5291316e6c84c607cc4104979199cf2238d25f5d29131260b898473992e866293d064997d752b58a651cd7,0x953953b540a4d55950533a9aeac341317039528e219b2a91f4ab37df1df3108d7cf8f8833d3880decc672555688760c86211af188f50cb34954db19cc49735c46f405a21026b9cd260a3df545b9e2ea59287b77e3578a62a66a6bc9ca89e34667a96a1badaaea849af2c6a17bb0d386eb18995477ae621084235fdc88e69c428,0x926c67b29cba925314a684c91273f09167319eca15b9a9536c8a33f9359974d1c43ba273c4211ae939c5172753f54d53d6f523df54776a1be50a5530591b2994a97a866eb286aaeb27ac6b3182deb02a7bddc23889cf0910926828bd4d747aa89142b4d1dc47a9754d756da9c6b515b6c61ea8471122e2108d7cf18e2245c242,0x48269cb29251c835915263167e09a6264922621298cf2817ab3cdb13754753d1aa6ccba925314a684c9448c898af82a6ce67e4eb2aaa08d53665e55ba4d8be54f54c9525f9519cc5180d9098c98cf3597cfe49e69a6998a99f8ef3d4c524a9134c4c9252690a8c65099a2d51578b16d15e5b6d12e8915ee94a9672930ed014c4,0x87c667f23be8d7c82398213182228e1bd260a043f3f67215315255977ce56a1aafab0ab5acbaa902b9fa712a339d52ad7dd55d750df8565345ed9b5dc8ce46a6eaaaad6a738352957d345758ef1e16a9cfe4aced6a278f0340f20b9467e48472411cd4c67a9c529813aa2a839acaad1a982a8967933f59513d31ce681e476502,0xf8c7158b58cdf5f150836c6224494e499f82259c241a560d6156505f245a6bcabf6bfab188243d3673d546fb46157d545bacfc398382a67afa7ca8b3f13bae3e1e876292451f0448e7f18a3119fd3ab470de487887612984c623d904b5e24]) (by decide+kernel)
def stopd8_1:=stops 40 [0x4042fa3ce05bc0b487081dba3428708050a0eb8103f14708052a17e806dafe111efc026c4348910a204ba025fd0216418bb9c44c9e1091ff11f2ee63a08440a180df00db5fc223df805cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1140 458 [0x84e8eba7b1cd08e20bf18877404b7b3f0096b08412ce412266708d7042f820ac0f9e07831ec91e3ba090f011a6096304af808b33384ad8255cae112e08772bc216c12a6082703f18253c0f9607b703bf8f40252d2333de2a6d7708e20251d9f804a1810ec68210ae093f01046024ec217dc76a10ee0f26100ef6f440126e0f24,0x609ef04f58f4279c13c6104ef809db04eb9d09d3209cf0139609c708270c2026fc11c4257db8137677aefe2239d3884db9099a097327bbc4204d70fbf8136615ee225b884d79984d5809a7467a284235e3043077b08d0268c8267c1336099704c98263c04c58261ca30260c12fe57812f677a639a8e71984bb90bd412e64f778,0x38290c145e0a1b0e8850390cc639aef04147e0414764051b9d109eb27b1cd0a333be3028bd18184f981604c1b3cd725c28ac080a273a014468c47a143e160143610142e7427bd18831025fd9eb5c40a135b4e28c4210180507a3108282cea70281c85f5b1813d64e05018725a04bd9992f19ae013fe0c27ecadd04fb827cc137,0x2abc155611cee815060a6f05238290c14760aa728c970c27dc083f6613a6026fde84c58261c1b84b982a8c153e0a9b21536bb03f2f0a97054982a3c054582a1ce85418269c0829fc053d829dc20a732029bc257db87dfcf4afc609a77f1473a4214d68c0a3b278533827bc1f7f77853185814be0296c14ae0a5305278292c052,0xe8208e052b8118e5b84cd811015de16015d61082b9cea02b8c2c2a2c14e60a530056f920276c138609af04cba310056d9d0ad7081052780ca388264c334e27505e20ad30159e0c2dc1082b2cec6085438292c09013ae0263ccc645a05639d105e015860d2645a08f42afc2c40855d8423882adc73820b710ab34633053a07cc,0x3b059b842ead02ccc841c2cbcb3c5c2cac164e8cd70b231e858f843be3108104f783a016361082c5c2c2b5c2c2abc14fe0a5f04e78f4268c479efe7042aac2829ec16260a5b0a0b0f058595dd0c27ec0583823f09cb1e805818267c3315568ee47fef8c4bde15260a77015fe00afb2725a057b93be8f784f18404e3bd1082bcc,0x2785e793817964e0eb18468178e00bc323d0e177e02eedac2edc17663d18e68175ed617564e05d38a3817460b9f08405cd802e5c8639a1c2e4c171e02e2c170e00b8305bf82dec05bb82dcc91ce631cd1f7416de3616d60b670b302d8c16be0f42d6c16ae42bab42d4c2f63ae31cd0b4f2781696d6168e4e05a18638167e8c0b,0xc4706218efe187e1061d877a4061b80c3306178f44e4b45f9b08df740615b9c309c333bf9ae08c237d418468c40b00c1f00eb101836477f0e182e3dc426e086098303c8973d0c0b060380c0305ff8417f60bf705f9aa38df379a0bef0722da217d6efe8da43be17ce8c67ac2d5c308d0be3017be10bdb7b25c2f5c3ae77f0bd3,0x33cc19de033ac19ce0ce3019be0cdb066b8334c066780ccb06638330c197e0cbb0471065b8361a19060c57061d8417d60bcb05d380b434b8659832bc19568c0ca7065180327c193600c417d60bcb0ef0c9702c324c191e0322dac321c19060c7f1e863da33d0c7706398031bc18d60c6706318317c18b60c5706298313c18960,0xcfb067b8]) (by decide+kernel)
def stopd8_2:=stops 40 [0x1c1068e0e0d54684cc7234d102e487052a3412a438bfd1a12721c25280db5fc223df804d8869122144097404bfda4408fee591d2ff091fdc621e5ffe2ee7113278424bfbe20f7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1326 763 [0x1ace2bd6865d80358c11c10d0702ca69b1826b92e1abe05cc0356c06aba30354decf441a9e08e0681848344da06a5939cc0d475b5ae8350c6b0d3f047101a47034ec1a6e00d3301a5e8c0d2b7b4e06938e61a4628e219c681a3e0d1b0067f8483451a068b8e382092e0689bdad741a1e5ac4342c1a0e0cb722ad0d03067fa497,0xa199625cf4ae5a1bb60dd701ba60dcf06e5841b8e0dc306df836ec06db836cc31cbb5a28331c893449606d7836ac1b4e0da308367c19fe41b36af5a31c4099bbfcd3bd021ebd686cb8d61b2608e20cc30ef0363c1b168c5f508e07108457ad0d8701b06035fc01af623401aee032fc16ac608818caf5a9cd61ae6035bdac35ac,0xe0e3b071b838cc0717b587158334c7b861780389c1c460387c1c3604385c1c260383c31cbb5bcc506679116f7f2580870580da30703bd868190701bbf890bd77e32bfd6cabed8a6a77a3d0fdfc37fd1820b1deb996558e28cacda1cefe1bf600df7023bfa70306c8162566d8cefe9cd61be60def06f58379c1bc63bf86ef87b5,0xe93074783a1c1d164738ffaec1687438393c1c560e0f06f1836dc1b660d9306bd835ac1b460e8300bbc39fdce1a7e0d2304bfb0d0b3f0d0cdf066d839ec1cee0bd11687e190e0c5b20c437b3c537235667aa7eaaaa1ce6039bc1cd60399c29aa1cc60ec6aed89697872f8396c1cae0e5307278335c186600e4b07238390c1c7,0x1f883b9c1dc6e620edf5b8076da3106b03b5c1da60ecf6b0e87072b838bc1c260deb06dd835bc219c601445b6134322c18c60312c4f1599eab396c30ecb01d8e10ec30ffac3f0e8701d7e0ebb01d6e01f760b43acc83abc021d56f43a1df03a9c3f875183a7c582d0e8b072983a6c3bc379c8176e20c5f0811074b80c471cc3,0x21daada8d2a3bb18d3de11c40791b581cbe0e3b070d80f1f01b9e03c6c067980f17460649831cc23d243c4c3fa70ed41fc2381b96419de1063582381e1e0f0b00783803c0daca381dfe0efb01c660e1706e38370c077b906758323c0186e91076a1de61fc03bbc1dd60ecf072d837bc1b7e0339c220c670189ef4667aa5ba1fd,0x138376c0b3d9199daa8fc407afb581eb600f5703fa703bbc1dae0ea307498388c1bae0cfb1ec91e76a47e077583b4c1d3e0e8f07a983d3c070f837fc1bee0df3007a583d1c1e860dd306cb8361c1ae60d6306a783cfc1e760f3703f86a18349c1a1e17cda067b83ccc7bd136c7e18a60308de938503cbc1e560f2703f90a852a,0xe03f8c97543f4d6e1cc0fdf07ed840b03f5c07e986391a107e78b11b6e07e58507e39587e181703efc1f7608e5b8c64b8cc10fb71e8810fb36bcb88483ebc07d583e9c2ac170fa309ae80f9f07cdadc15cb807cb83e4c1f1e0f8b19f2e1f0e03e0c1efe170f7b1ec75c52e8cf041eee0f7307b783dac5ba561ece970f6303f87,0x1062dd02c107f082da3041ec20ee1155b558839841bc20d60106708318417c20b65d504e6082b9020a60413c20968c104702086b7040fc2207656206e103308817840ac877c666c409c0811bd0407c203612ab683ac405c20260403d1820160401c08400c9756c46a4710846bfb2ab687ff83fec1fee0ff320fef241fd6561fc,0xa1f82226110f08885998883ab768859842bd63b4440c21fe10fb2da887b843cc21dee710eb0873908718437c4b886d9deb886b8434c1f88678432c218e0fc40861842fc217610b70859842bc210e10ab08539083f8417c1fc60fd707d19d87bd93e0ab563b4428c5b8213e109b084ba5d084983dac211e0fc422d63b4421c902,0x19f58ed119b07e210e0465dcebdd0ac66540d119320116231e39fdb70117d7fa6bdb5619503508c58461c23061563b40445fc22f612f4688bb95d6ed5ea10ab0853adcb60ab117308b7845ac22ce116308af8456c22ae115301f88a78452c228e1143089f844ec226e1133089790895a33688938448c223e13e223676222e8e9,0x8485c08e78472c216610af091f0f7f2b103f2b7685b890991eab0483c8482de89038480c08ff92715b6f8763b7dc11fb081fa77a11f708f98d704b1dbea11ef08f58479c23c61bf63b508ef8476c23ae11d308e78472cbd15884399c418c1fce0cb62edf11c70238611bf088dd95a111b708d9811af08d5adc469c234641ee61,0x121f090d]) (by decide+kernel)
def stopd8_3:=stops 40 [0x3ec89df2044c437825306a201b6bfbdf8440f15fdefc0274434bfa45bca2fefde09032d2d220414142c81228e92120c4f883228711321247c4389e51c1c4b68d0f590e25d40837f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1176 1160 [0x6c882cd6545f8544f6afd715cb8492120817375463884235ede4950504755205aa311a0d49dbc8ae31314cf4013b09832a9e6b18ac013b467b24a25c4c94c250808aaeaaf954130654d7854846a70bd6a64a26dc952ac4d32534c14c78968ad3098fdbedad012f28ce756283fbb5bd5012f463323e040366df9d131fd756025e,0xa4a34779bcd105ec44c946636dc003ec2671c473b4140b0906a369a11c00fb5ba7253895a241a9c4d3edda46a66a86a6789af1ff26a11ad13d8bd73b1a39f24ffad9663299b9252a5bbbf459794e3255cfa76b526989502cd49852dddf933e5c19fee2befca801d8f6af12253b6af5ce66e7ca66e98875f688534c4b777e30de,0xcf72dc229a2cc76a28d0414d346e264ab4c9263242408c685db4421b6e9c91310220585cb44d584a6c539e69ce37e7a5ab477a02d04e69272493e5b31636dd34c46fafa57b47532dd346e264ab27df259a4d1bca631400ed2739dfcc67b36e24fb4239cd34c010b16e4b33e0688764972cd7d269a7234eb6ca62b1d4d3046782,0x4d337e291a9ca9faa6aacabaac1aa698233a6d68d70d531e1503af49cabeaa41b485693cd27da5634315a6334f4ac687e8236476a14d465a93352e6a6ad4e9aefac6a84d374d302a059cbfa8c4a85bbbeed62accbe6aa370fb6c8f1af9ab3231a46b42e5a2ad1e807783f905a89b4bd2f6bbe99b192136d5664b5639298a6a0c,0x80c86ab3d5b31c95354c59eb2292dc221b2256b41049f6986d0f0688027614cad056796d134c4d5060d46b5411ac33d55f55140916012f214190df5106cc4d4d1b6ea8b55c7fc86abcd03f8c018b1ba66e8fd403bc0249349a6b32b1a56b57a2b3adacf30b5336865b17913196684dd644edd31f9533db207e70b403bc934d3,0xc869a4df50e688913255b7f1046a6e099fab0a8322b4c329a9066837fa2d94ed4fd5755e56cd6f576579d534fcd4ff520da49b6538c1265a25134102d2338fc4c3686eb7d0ff6a4ad13044139b53a6a8ed3deaf35646ab77f65ab8b494c1155b56156477e4b7409d67792425e48fc09f694cd11e87b344c53534159e836314d5,0x26e877c66a50bd197546246e91c4211afece25a01f62548ca0346e23192e33064f440c87fcdd7975257b5122cda39b1820b91f8a43745bca9095629aada8eab2ab9ebeaa116d095694ad115cd1bf8835da73b4f36fa8735136a76da2daa9355f6aded5f1ac1b57e2d625a47e66a6ab31f29a64ea14ac79daa4ab5a8205ab4f70,0x249119e1d43631492e82b51711afad2389a64a9126cd34c8d534f9e4dc113c334c256bc9bbb9038f07e4f3af75186e099c8a63bfde70de32dad7fa6b86e1801de448c9]) (by decide+kernel)
def stopd8_4:=stops 40 [0x3c21247c418b9d1c0c1128d0e990615946821506cd07bd1a22189060a146839483141afefeddfdfec32a5fda80bd9039fe18427d7bf0881e2bf804fc12df691021640914749090e226c8ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1177 1434 [0x8c75225738c9047b829ab9a84725322828f7dd2dd37fce27afb18b9db8f2a1c9175fc626084b5f41149ae442104ba4a124ddf672991439aeff9e633d043954812dd266b10114c21492e21aafa008584290765325c04061c3ff5e1cafa6b8208069e0641e6484b88f673d294c14cfdf08e756d249753ff5e16afbccd7090497cf,0xe4a648a76d35305a67a4ba42862a8aa0b2a32aa42f75a29d54f42a56cd411bf893931f188512f7048f1d57d38e491e9c90328489038aa8c8f32856a7ea853517d459d45d8c5ed363f17353d3df46b5aa3b91f89a69b970a8854954dd4f5534c118c334154d54dda8a81e7bcf6a3d98b595503f37090a56310baa2c23899231c9,0xefe9a69a69a69a69a69a698988974d3d7018729131482e4847398dc70411022919833af2ea534d34d34d34c94d3b15134c4c4d34d34c4c061d1aa9a6992e8958e4b8009e933e4f6839735d17e894f84a4d34d34d34c97134c94c4c94988aa248989a6264a6220030e972d5520c99f27b43ae4ba108c70de00c3a54a698a69a68,0x32cf21fca7c90518e93258ce754e2253e8012324d312e1bdfd3275a68e3da99cd5535d49d6893cdf7c6b7bf966d02fc653e9a9975233dfe5489833ad9e508666ddf01234c6339d729c64c625beb7bfcb18e2108d710a268091a4f7c2fc4fca677f149ac946eed0e294a9521da4e354a6092ea633cfad0a819dfc94f807be25e4,0x8a54fce2d9c9a9eb16a46b4c16a2fc400ef4607e29124d1b0d012f26ae4674f9add221a112d2f1b1f2f5b9edf355a5fa03f06496752e24809780fd3e4fbe497e00778018b02627e477e4560077872a7cd63a40b4b56a94cca68a69a96db2e3494fb3c148d55557d7d548a6fba95cd7657b4b5687e62b412fc04bd213aca9532e,0x4d0c6c8cec6adab06b1aa5db4bc6a14d42da47e9929f00cdc4bc85f889791492a5046a13f24a108516d47b50b368204d4997e99fed148919c47566e6b2ab92a57b4c46960d38da8e469ded8fcfe68894f922992cea5d131f97e9929a69929a6989a7e56386f0529173cb3003bc27c107f3d367b692faa26851826b801de49a69,0x2609af1589f3da57eb92e8bf1312612084d30517e09325c18c6758b4f68512e099ae894e235957b7f9682124710846ba938aa319d4ae7a8264b500691f929f0949a69a22d23f4d1b8803ae25d3]) (by decide+kernel)
def stopd8_5:=stops 40 [0x66108d5242494233108d087884685dc42036d7f7bf0881e2bfbdf804d89d1060d0d2245fdf7ca204bafefbe09032d2d220414142c81228e92120c415343c9f106450e2260cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1529 1095 [0x2e38ce4fb38bb7bf3682b438c619c717c38b64fc60c9f818b30c0190be9bdb7c5dbc38ae1c530e2784f83896f400fb020d7b864711c38861c3f02327618af018387638e28c152b5c421090e1b870cc385e8c379af07f99f27b42fe6692e0e158bf5bd350384e4f80e1190e0f8706c382e58e1bc5e4c4b9af27f99f27b43ae4ba,0x8c39be1cdb0e6b813eef8bb990811afb3398c19470317618072bc5f5dec03ec2ee6117e39a64399e77d3e4ba00fb0e658731c867bc21cc333babab4686c1c1cbf039761084328618b7018e5b872cc872bc39560729c93e39461c9f039364392e1c931ef85f8391ef4722c390e1c830e3f871ec38ee1c730e37871ac007d93be1,0x603c85f6c1817e8750c9f1ccf02ce341605877f074fc9c518e920ca9a3074ec3a6e10e99874bc0e9593e8012320749def83a462fc747c3a3613e3a2e1d130e878742c77f0519df89ae40e0329e180b21d070e81873fc7a38d63bf839f64f9aab4973d19a3020d7f9d919db0a33bf82329618bf018e7b873cc39de1ceb0e73873,0xc876dc3b66076bc9f1dab0ed381da3210ecf81d9b27c765c3b261d8f0ec58742c38e617770ec3843b061d7f0361624678c3396195f0c6585ddc17e3af61d7703ae6f41d6f27c106c1c323ad61d670eb181195b0c6380c757c3ab61d570ea98753c3a961d47463be39761c6f339ef7f06fddf1b036b977a0677c1d9c655c0c618,0x61de70ef185025fa7d0ea3874fc3a261cff0e6d871ec399e1ddf3be385e76382e8c97105dfde8d2b8776c0dd986ddccc46c6c362e46e99c4f87eabb467cc5e32d6190f0c6b8604cec5f7d69b7d8c43bae1dd30bbd81b132919670c6985decd1c2fc773c3b961dc70e87871dc206c3cce4679c339e19630c6780c770c3b7e076e,0x6f0c0b90f1f81e3b0f1b878cc3c5e1e2b0077877ac3bce1dd30ee38762c3aee1cdf0e6b871fc8713c3c4e1e230f0f8786db33470ec0e07846fbc37d61e170f09846f5dbfb4783c0de986e6c36de1b5f0d6b86b4c352e04f8349e1a370ceb866dc31b6184b0bf19d8bcf85dfc1f8f058781c3c061dff0efd877dc3be61def03bd,0xa658e1bc00ef0dcf86d8c27c6a0c347619bb0c6f85f9c7a3d261e8f0f4587a1c07e3bd61de70f41879fc3cf61e770473f268f3990f37879ac3cce1e6309f1deb0ef38752c3a063d1bbb46339559a0b19730c0d81e5f17e0f2d901f83cae43ca61e4f1f8b503c96f7c1e4717e007780778c27c790c3be376e4cc03bc27cd60b19,0x7aec38261bf30ce90bc1804ec0de186e8c846c9c36461adb331a9b48f5b87acc3d5e19cbf559a33ee197b0c898639c304605fbd69b53f17830f5587a9c0e7393ece7a025e1bbf0dbd958d8f8674f9add1977031c6181f47c5fad9fe97e80fc77c7a8c0f4f99c9706a9ca303f4f809781e9b0f4b8775c3b961d8f0ebd8738c238,0x256365e1adf27cd7ce330e063cc304ed78bf9b3d3f178f17e3e1e1f0b03e0e43be3e06125cf79a0f7f87bec0f7b853e0f7984f8f4d878fc2f1601b67036561919830c7785e2c0f77842fc07bad1a1ee7087b8c3dbe07b6c085e1c3dae047b4c3d9e13e32fe18eb0bc387b2c27c7a5c3c7607b1c80764c39d61c830f61807afc8,0xf8d9b81abf33246a1c2aed1a3f0cff8f78cdf8663c323618fb0305e7717fb5a8d3d43e5e1f2b1e887bcc3db60798c3be61f2727c773c3b361d530e8d87c8c3be3e3e1f1b213b8e198706c3e2e4ce12e8f41b4317e220de386e9c37064ce28fc6ccca55768cfd8662c322e18f70c15817f75a8df47c4c5f8e77846fdc2f1ef79a,0xbe3dc6dacdfd00f9787cac3e261ecb0f358780c7a219cf71b6b03676672332e18ff1e820fad93e370e105fa6fe9bf8213e3eae077ec8fd9a28c448332604dfc7cbc3e561ea70f3381df70ef787d4c3e9e0755c3a9e1d1f03a0e1f4b0fa387d0c3e7e2fc73cc397e1c930e2b870dc383e01f3b03e6e38e3ba3d1f330de386e9d1,0x2e3d07e4c11ce620820823f1e19823f16d79743f0e8c56dbe0fc184ce0fbf87dec0fbb8013c0fb9b3c30f4103c161d5f0a319cab2d04667c306e23f07dbc9f01f6b21eab0f378781c3bfe1d5b039ee1c97047051eb7f4367e06b0d1e48d458565a34861a0300ccd8647c3206060cc22ffeb59a7aa3f1f2f0f9587d9c3ec6143e,0xe200320fc1be9dd6b3e3e27fd1fff03ff642c41ff737cdb1a4b89356a6ed047fcc081fef3a8eff19ea1feb03fce1fe3023fbe041fdb21df1662fbfa143fae8c663fa610843f9e1fcb1ea739a41d6b8b1fc71ab34efe87f0c9f883f7e6f8fdd81fb70b13413669dfc7ecc3f5e07eac81fa76b1083477ff50fd181f9f0fcd843f,0x20871041bd207f103d881dc40e66f903787f5c40d6206710318817dce40b6c61a40ae3d20530409e6f90258811c0408635c80fcec80edc2343f113df4ffd12037101987efc405e0e325c5c80ac099b44809c4046201f100da31be3fde1fa703ee67607fe89ef8a7e07e2f4201702c804d192e401e6f8b9005814d1a025e66240,0x137c834c419e0832c8831c2ed6020c30dfc42020bf04036200307a417620b70416620af10558829c7a2210518827dce413666412e41f90498823c4116]) (by decide+kernel)
def stopd8_6:=stops 40 [0x6351dfe3bf427788791fdefc22fef7e013627441834348917f288fbe09032d2d220414142c9090620a9a1e4f883228993c21247c7f8870beb4f7fd84277d9fddfb7fe610bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1370 2013 [0x7a429e0214b10a38164286213f215b213b217970484dc042664fc032bc2105f810404618c1faf4a23ff410dfcf484bc027b9081884ac10938848c108f8211b0422e21131e90878842c420e1bfa108840c220ff107d883dc1079bd20ef041d60839c41c610841be20db04705d106b810cab0af720bf100f8801c03f569046ffea,0x4056200b087edc48a5c21c710e1886fc4376afc0ad21b710d98320c435e13f815a1099bdc86ac37f420869c821a3090cf8866c8865dee23d21930cc863cee431603bf7bc7e10c38860c10bfbd4fc85ec42ee217310b7885ac2c2167042c638e0b390af810cb347e2dfc82fc404e198ff987ecd23b91ffa910ad8855c10a99be,0x444e1be439e6749ffbe44463d1be33821085b5e10279be20c47a443e12221b110b8884c441e0527fefc610e5a30882c4b8431e661083b5e4096204706e192f19ae0440e3d41101938196e18e10c58104076d60fe381466b88f5043fe087ec10fb910f9910f7887ac10f38878c10ef821db10eb8443a621cf10e5821370418642,0x99c44c6225f112d800fb21612e44ae6f8b90eba056865f8057ccc216b1089820db2b122531127a33d207310199beef07fec3f9607eec0bda7e056a224b0df1001f61065d8891c4b90cb81040de111e91218058447e28e0911d8971020815c842109111b888cc445e8c56dbe10e9819c21934ff0843daf0814d9e1c67a08088ac,0x16188afc457622b7115988abc455606f890eda04686638330c01f63df4fc8a9c454616df25c5d10cd8216f108b84837ccc481ec40ee20371b9009b616a715fec03ed02347f5c87efd18453e748a6de878d0840452e229309147859eb7c8a2c4b82029be203f9e8c47a450e164506227f1ef89faf5113d889dc44e6226f113588,0x622ff117d812263064189780da19a622f711798f50fb90a58208b2d81a185e33f01b422ef0822eb37c122e712e20410438447a45c601645be22db116b8897c10ef80ccf1dfcf7c4fc6f915180beb77f0868cdf8423610820dae31068effe91698225b02c22cf37c03c312e20ccb064b81219f02081fce823bfc67a459622c71,0x468e234300a3df4fdbe45ae445a622af113588a8c467e16ec488bd192e2e43c62016a0cdb221a72211f107780fc66009788cec178fed81f933b03ff538466e2333404d28e2232f12e20824cb5f6901353f108232b011338419ae3dc10411e6618668c4464e3d12323118f8231b37c8c5c4ba3d023130b111878230b37c8c1c46,0xe91c78238b119b88bfc115b92715b6f86ce43d60ce3203f1021ea0400ef2238704706237f11bd88ddc46e6f48ccc465622fb117788acc4556226f2224b11b788dac46ce23630259888fc11139be4426220f11af88d6cec880c06ee21e7066f8217f10a78838c418e41f837c2357009788d4c3ffe1fc312efd805a1f91a788d2c,0xfc47763d428855c37e00691db86f91c588e0c11d991ef918188afc44e623af02c8eac474e44456221702f2e43e60805a4746033ac027620f7220cb2b20a733d7da7a2239f27e473642186e1fdf0fcb8061f17f00b4422bb37c5c87bc7a19ce012f27fef81f82c8e5c11c985c97004bc2cd1091883cc37c13bad67c7c4fa0fdbf,0xf488cc47ee42e12e43f648484cc9f8679850420604105786307f8c3f36447fe91f9822c337c886c3fcd0cef00f188fbc47d65ea1df0447ce0d047c601e312e9f907d9106795b7cd7ce6bf3d3eff34f4447be4fc8f6c911eb86f91c788e1c43ee7fda042b6082ac3af35ff6847a6113f8d011e7a3111e588f1c11e181bf00348e,0xb09221890fc37f243b28fc90dde84816023f30476e4469621ff0dfc47b82082dccc3d1048666f840ed23f240b11a38242f12159116f909f92138908c483e22c7113f90911b8241b0482e4e5b0c0904c19ee8fc6fe481e20b30ccf78ff387e7c3b91ffa8902c047ae23c321234312039be2230b045b6f4900c0b23ff11fd9036c,0xbdc91cc891bc37f0246b4637f17ba711233bd58e2f724632245f1e922d80915c48a601f705c4913c6b92258f4911c0469e122cb11419381a1067d85105d88f01feb0fd1842240]) (by decide+kernel)
def stopd8_7:=stops 40 [0x9e23c040e88395024a0a1c7f088013a21a4fd221440974048591d20c43c87113278424e11a0cf708d276b846830512adc21078fe113a27e51012164748310e2264241baff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1039 2333 [0x349a0ad009da313275a67b2066b44aa0a51cf70928e4c1410d56311ea876c10917289dbd3442a01de42249129efa6a5416fe724b3afd281f846be849efc85e4ea17abb03f4e28c451c1448dbe31bf8c42859cdbd638bbf7794aa0ffcbc71db7ac708a8528e09ae4b8894a51283fc428c4252531652393fd3a17f89826982671c,0x9a69c4c2387fb4925c2151753555546e26b84cb498a048fc5299248ccb544c59513252612b5c15ca3b9a7bcc7e0851827734ef69eea3f047aac063c2bdc414ad9c848bd44ab4211ae9c10063d18211c000f0cc41dadaf91f82b24939d34d980276130f53132530275134c94984ad756804ed18a4013b2606a3415a7146292490,0x9a8564913573ce190ec552f1d80d384d38923512cc26de31a8922bacbf50e48b47b92896728af926d7a0b6a244aeb94d30465a2606d4d58d5f55fd51ba2a54392e823de53521b08e48224d0564a71cd63138c12bebdc44b39620afa39ae79ae4ba3d0996988966216d265872a235ae7ad7126d924a421a7b826256863518e492,0xc407eb9c2659af93df3db35a6b1d23eb3d0a55929a611aa14f1b5f00ef7b92a5987fe5e71324039c6be5807786355586db15b35db5371e5512b70645bad432da67ea244d588e73de400ef29442bc9657e4139c55fb6ad466acd6196d09a665915cf23ef2cc03bd252a6ea0b9d45585435f2c495b52c6a61fb8afb5b366559895,0xc14ad4bd54469ef34eb52a7b9ea478dfd10545eb224aa9aa4b6a9dd47f518c1935000f286d3de3f42f46d06f3fb80c7b3d55b312bb0064988369ef0056c3b806f6082897aa88d93de9d630de0a17aca11d54545955b56b5427557d52155122b26bee080079286d013b53ac659ede719af701e32b0c8f104d0972adac9aa86d3d,0x244898209ae001ef6dc00edee200eb864660095b5e45ea007fc7b884dc14d12e7aa44c5209211c143211c4cf6e1a0609ef207d70a30646600b9a45aea49d699e9af2a494c52982e2611cd6a401430a67b70cff04f5903e98f7400eb949e8801af268975aea55b8a62cbe93d9042]) (by decide+kernel)
def stopd8_8:=stops 40 [0x93f5a44bf895924fa1b6bf8447bf009b10d224428812e8097f25f97b399054a18dc0f9806dafe111efc026c4348910a204ba025fed22047f72c8e97f84bb8c43cbf9c494f97b3977f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1142 2538 [0x55f8841a82e392f500958518810c012b0eb49638a3005cc1c012b4826b4812010401734600958e38a49179004ade525e4f4010b484c673448b896b8470388420050d28172426339a4e28c11031802864e6b5226290494c98c95cd0ce6789698341c13e610060d253b58c970453ae00b9949ae48c8ef92354559245e4d79148ef,0xe108135cd693051ceafad497ca52a6aa76a86a01f9d3557552d7952f3af0079cce372768b3184b5d2ce222e0d0b04fb81f7c0c4e0069c97d7d7b58753706736b3aaa49255faf22e03cea15760b96924393b559504d3275c98a9ee9ea0a44c52890a54d54238001e67b701f6c8188c18af363bf58c8b8095894f02fbc1d02f448,0xdf65a8ee0b9e08e2275856a6aa82aa58d4d7095714600ad8667b2aa8d7574e57a8ae11ce60805860433b151122e12235f58c71122e16a9ca9296d5ed63d41ab5ad546bab8262fc53f56752dd0813986f5f46756bcd2b8803ce042dd1af183ac41aca5414808ac4bab30c9571003ce0490e6bc623d42bc95708e6b91de1a66053,0x137654898a79929c18c111ce9c650998bd2fb7792e48af71139f3cb39f491df2e4a94d31377c6211ce33942f5d9f6ef25d238801df2275928d749c255173155557953dad523f1d401df093a866a9a5350d30aa62caad6a39ac2a84929c400ef99e5315c599c25b60d0f04fd81f8c20c568358cf67552254c6a9d5099ab351701,0x724421dcfd4426afa21483a085aa9ce6bea08891648214ba8916124aa203754354b55758c412ec82c8d6323eb9faaaa3310ec9147c10a5d8c75069062a29ab30de4ba21d8a51bc11ec8b10a538857cc60cc609ce9d104de988e77459059289d891a85abea2aa3aa3714b594cbdd922269ba93100e7061288541013f4cb9ea629,0x789125001d91e6ae2d835bcbb4cfc3d9c1a2e0a034b88004f0cd38cf7966a970344c9c6846ba4c9724013c001da496b5359ccf12df1ec0c1fac29735c119a147b432e204a494c52982e2611ce68638a41306405d34beba040823b83a2148be28b2f53955753d6b523c77e70598abb249ba848a9a9e84b2a83ef7708e73c84a,0x2925325ca609c607ce4cfe4d534c974f5c972b3e5cf68307eb6b92e94898931498]) (by decide+kernel)
def stopd8_9:=stops 40 [0x164743fa80db5fdefc22078afef7e017fd8b7f45fdfbcd2fe916f28bfbf78240cb4b488105050b2048a3a4848313e2fe71252f650a84c2491c2411e89ce1a0fb24818e04a20d1a0b324bfa27d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1574 2730 [0x3181f391982673ceb92dc36b3e789718f6183fb9325c5aea31090221893916a31ce600a190035ed7524a62be53d629a0e2ce633d91578035e249132464d715e99cc146f3ae2035e407e9b6dc0d1304a783f9818bc258e07cc013f466bcb422043da0c1fbcc6b0eb42a1af29a69a69a69a69a6a66389269a69837bb3f134c97d7,0x1f1a56410cde63148a53837be529928dfe261ae47cc95211ace6bc661b821eb92e7a9024fb182f9c6825bbed33c4bac7b05b3fba01d708ca778a7ae9a975ea007fcbdd137fe467192f2264fa73937fc5808ebfd08e6bdbbfe1b04d4ea357a0c97fc4b9c1a3605a275e4b31337063126225c45ff4d8a6b96c39f5df54a44c9721,0x33c4bcc7b10c0187464b88013f06f3ae8417914f5c64d7a4cdc066ff898a997013f226ff9150a4bd5d541546d2a86100d971217f8988d711bab1a803ffbfd4956940d0410bfd272580bc92bfc18c01932628c51862abaa9cf95d74c4d32534c918c4488535d47d2669af5b4dfe25de0d1f003fd99c18cc2279d339d725d6ff15,0x12e1c2b26b867b58e118d131261b892f19ae1293044de5296219735d7397319e9ae73211a00919020042c896618027e0418cd5511af20a4970826872496af353587504014367a85038200c40b42a1a01f6096891704d70050c49ec10906e26b92e29ccd511ae01dd93840343524a64b94c138c0f9803063f5075ef5425c14d67,0xf5f6545d866fba97968346fac1b897ba4111b0405818dc4934b16980d0fcd36bb05df217fa908e40ad9aa70926fb8c135c9708e28c662009f8f74e2bfe5409368009e4d1b89ae121872a4de4939c8092e0c620120d2235c1c568d43a5408b6fb28e251829c46bca708b68620110165d2d0efe9510807118d0b66f7f1df08e731,0x6b753d0dd15ad003bcce4b3275e49ba618846bc64b9ea4d4a69aff9372153154d38c6aeea1248a0cd0091cfab0eb66b18b7d53bf49979639a41b506ef436386db0d1bef261a4603080f031d8996970d31da6d34178c934c146bd981da9b861ed5ea2acaa1bbb5af2a5e75e2e7eb4091c00d399c1ac2ad0adbaacd5db576bd265,0x6fccbfc4103606471a8d3bda7b34972bfe0a86a48ba39cb0915f27b22567575e6ba1743a8c15e95f75235a8064c34ad269a3fed8c12fb4a4102e0643160d341a6fb404ec793417ac9a9661ce323f06b2ea8c3430109c0d5ac67a344d25da81fc68cce6061026063f15cd339a6eb4f06b382f385d7fa154b8c9ba03794e266045,0xa028f00adb254d55f49869ae24c6b1a50b4481dacf24cb8904118193c5bb4d669ced8fcf8682f7a57fa724d4a75490b404330bad48b6b54d27da097b346fdc103e064b1acd3c5a7c3465aff94e1bc6247514620cb5201a9c2d9b2e3125fe91c4d2ea80abd11ea51aebd0291f68085e1073a912d4032616a1a4eb452809a5e8d0,0xabab188409ee7eafa9c339a0027866986e225cd70996650426e0a611c911ae9c325aa6cb853d510a2adea0bfe3244e9d558ae2a84a94e3b8a5ed007ddceb19e942d0913669dfdeda34a96880fb82538c6625fe0d270184138194c05f34dd69dcd51f9fed7705f324c1053872a0bfc0db56457c9ed02ef36b5ea6ba17978cd78e,0x128f6410477a72440095b58cc11e8a6da7399c7051acd0063c2114521b8866b848902baa6b58b552d69af3aa23c5426806ae215b19e968d0729a5fb43424478981904158195c06ab4f66a0ed676fe8c3502fb8933535594e3e5309960b92a93a9aa91e72a7aa92]) (by decide+kernel)
def stopd8_10:=stops 40 [0x1dfd31c5edc4c20e80db5fc223df8043485101216474830ff09b38bd97881a306023fbdf8440f15fc027e69012df6910216409147490bc20d8829b04120901ff1fc22001fd4ffc0c1e484337f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1118 2982 [0x8d740286030700c6e06958392e86998283c1daaf282ff8354af0cdc971002861980326325a7a28c01af002e9b5e5d12009e9672318add9c00ec06e20d2f4b88004f0ce633d1bff09b8834ad6f31a04d741e89423c04f48a90b6d5e00ef8f79471dd6388140a5c457b92837100256f512e89244ccdc22a004ad2801735b46e897,0xe1da87245d7ed1c40c832e890825488116731a0e64b98c433929e9ad2713a09ae124ba8c010b0852018989a24502ce53c2849ce0c628c4210ecd746e83905a33cd1a381609046ffc1b869d80d003fe5ee12a30dc133914c779cf3e86f196d6bfd08e6b86e1c78d167efcfa380e0dc34dc0b44a9133715ece633d91021b829c42,0x3c40a1472823dc123c415f539231c923d39228c91028c8f428a0d0884a3133a0d430e89da9ea896be9ef5958356751dc4d69423518a5a726169aa341c13095d45fe264a63254ca38ed4b6d19e9cd1c0f261a7e03673d9455cf55153708e240823831883448c72631d4a49095ce32411ee1c529528e212c725f9430bd7d4e2f76,0xc62014ec11c11de22440095a79c88e611c946b5319e8ad82924638221de0a26dc8a30050dcd4898a4b64847398c948d4d7005cc329828c10e64cb9ec92801d70989a91314936c4d38b98a56d205066c63335c55e20256cf01735b00b32e48af71133d4b339db28404ade8c73992f0510d2109099c486a7a0c6b56ae2a214a726,0x53d523d6d4f48d68ee22215414adb4d5cc552bced641013cd2aaa7a339f553de00ef9dc63921aa929c9043ba0a884f5f632631136c242d58c94076a92aaaa9c403264e20161c333d54b53d418177896620dc44f39037823d4adb6c49828d7b32dd14dc39abc8d44980ac61998a9faa0a892be84f34dcd7491a85b651780f39dc,0x51af43ffd8c17cc2392ebdc4018302973467180256d79748964fb182f98030625e75c017304bc1dace6789898f60b048979f509a626a4003c4a4c00ed51345e4c2cde0d4b4b88004f0b3b72e0ca1334261e480d475b98d08d74b1cb64b398319ae51cb67b432e6b82102ad8893b8472632d9e]) (by decide+kernel)
def stopd8_11:=stops 40 [0x94097f0f71dcb20c2947901b6bfbdf8440f15fdefc026c4e8830686912214409740481969691020a0a1640914749090620a9a1e4f8bfca5efc2d3c2532341c29e0e49bc151a1a14cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1200 406 [0x41b864140f3e7892e7a332311061b6461ee8c546235cc3cc84b3c4c3d6d38835c30b70473988de6bc9fe31c4572635f99bc5388d738e734274d37a30ef061d630e70261c6d76cc37c84333629d34c36d18ccc35c18698c33c1865a30c31c6b14e21186182346ba4e9a8df6e06a380c2fc9e1066908e2b8d38e468d78c4e5a6f,0x13b12e0a40af315346235f9a0314f041d8308b1ec238815cc446b98a58030c51c18a1bd1050627e313b00a13137098998461f60b65736277718618325e310eb82f1c9606f16798978127f9af1832d26ed3798958c49c18918c47c62363117188980c43c62163107188180c3fc11c30b7187d9466b84c06249b0098b8dfcc285c,0x8210c18499df08e7335c535a19ecc6cc9c1105b7630c6bc6356118d38c68c18cfb3c319b2319718c99218c52c11cd18c780c55c8318b6789ae0a0c3fce82618e11ae200cc61c4b98c18317f2313f205cc286c107e0c23c4b418bdbd10186d8c5dc6b862e63dc6210218b78c5ac218f35ae218b3ad98b18f4c57c18ad89662ae3,0x5b07b579e8a5ae63ce52e63c611712f6b34621e310b036cae7ced08de5f5cae7c2e4ef630df17fa445e1c170b3984c6c63be111f0423a4c25cecbd524e7348e4ff8d464b10620e66061a6106263b631d7063a6cf5ae218e7ad98e58f4c71c63860c6fc9c31bb08d7079a030cf7b052f3c418818446b98db803052c50a6b4c32c,0x22b084c2ec62862582faf41e622e66574635c17322716d13bf8c38c9596985d8981c191189fe109e9309f17a990f8c86c1ea13f1a47cc44c33131f04258309b2b53ff5e6416e6211af192e20c85c6799e20b6cc10c84d3fc320f2320b19038c80c198ff9063f6d7863ee9ff1836cf1698f98e68c7bc63d6051af9ff9e262fe31,0x92c647e0c9bd9e06637e0326b0af32671ec511a8f75e6ba1727f9af511a0988f9995d389e0c61cee7f4982cce44661c1b19318325f4b84ff0857498538bd4c96c2628e420f085306146f7c9fe192bbde66b819298419278cf324b19e20c46cce58648e44ff4214ad9e99218323f270c8ec235c39991b810c8cdea39a322f0af3,0xb191b84211ee20c49cce593fc32ab679ae0a04497329f0259e654e132a3082da04653e327719398c86c18f58ca6c652e0c6cc631e27f99498ca3c6516318318b191ea032872108e06ee28ad8d18919099a2bab2f784f0e461d6b68834f488dc383e13283193f8c9ec4ff167709918353c0610b690c2ac3b97aa327719398104c,0x98d41ccbac265ce156693998cb8c65be19865b6f6065ae47a196980cb3c0996584c5a3bccb1c9c313b065860559baf0416d98228cd0cafd9e182321f231ef0c7259ec608989590a3d15d79209e2c8c3bd6d1eb38b3d84c9cccb4217d218578621a25ea9456993b8c9cc657632b72bccacc195784f7170471b6cf4c9dc64e6325,0x34f06696559b1891b4cc9c17998784cbcc659632e719a384a369e964b8b24c5736334313e19d8667e333b199b8cccc2665e332b7a664e0b23d18ef97332306cb4cc7caf331b1accc5c66260cc3ca934778658e4e13df919858559a65ce0277706660e0e0686606f61b8265fe0cbec65ee32f3298d1de2acd313f16458cbbc3a2,0x66be335b099b4cd5c66a60dc0b5ec16a9851af0f3]) (by decide+kernel)
def stopd8_12:=stops 40 [0x691220240cb4b488105050b24241882a68793e2fe1a2988e2f6d3df873afef7e31e711a08b427d4507388d0ab9c44c1a0b738bfbbf1191fc223df804d8528d2fe9e61f784084a48ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1362 3288 [0x7c8cd07e7814aa4074659529da39edbfe4820922121f2240ff42088d49566310cc9f5007c64f5240a16b92d729b21e492cc515f4970de3134c9e28c5b4495f5325d4929829b1414c1b58d693af67228dd8b686ebea0aa1a8b2b7fc014348035e925d3198487b7fc0f6c6b215174ed440fac7a368d1ba5b1f0f4487a2924bff1f,0xba8c37a3980c38d783fccf13331ed20187264898a4de6c67a96d59d6157d935a7525d7bd9407fc9925f293a8b2beb2a8801ff4817a91e66a82a80cbce2a276da00eb8f5335e5aa333153f5615498800ef9ad4f7bca8a6af06b2ea8f65d56e1cd9772410440cc66bc41991a98afaa6b37fd003be5f557cab8087e1dcf64741a48,0xfb180256f6a44c1904942bc598b012b215318ce447a09eb38e08b5c404ac811c235b81aa60e48b0d5b051184090fbcd12e6ba710b03174cb2417316b856a7abcd44056c8d793fc09e6c607cc104015b031e34671802e6d797426989a9000f1229801d80b1c7535e96e46d3d168306aba5c48191064966099da40d532684061c6,0x49ebaeeaa2f57a139f200c1a310800ad8f40a54c565a62699e89ab513ce99ca41ba66d133d94c95424e728e28c42108d75da34927c7a384e05a1c09a584d1c48267693985139d89af43fc27d112e6b826861099980a8c9a60867cc49577e89af43fc27d25e335f9939e267e02eb3349916b439886aafd138e2005cc9c520af39,0x7229005cc083365fd437f422513ea6ce456383ae056ef711e8e158426ae0d5f05159dd087f898ae6453d545bae015b82583fd9ccf13531ed0b00a2c8056c8bd4667eaaabaef2a3bfa8e383fd335e630060c7aa7b4108107f814580056c204415a8cb1d54f5227d08e73101831ea9edd70147c3399e269e10146c00ad80ad4cd4,0x2b9a1c9205ebcc0a2f016d89f4125cd7244e565a02f300b1a86fcca9518b5093df6904712685f335c970405678844ac623d91727b248492f8a4b9afcc52060e140716057cc609ea8ae7823bdf549753dae623dc609ae4b93a80ae6223d900f5e512a44e5cd78ff9b7202e6431c4af9795eebca00c1810475515964b9248abd31,0x550034e5c9a3328db217d4a9f4d3155dfa907328e09ae4b8a33983fc425192e303e15a7b821f559f28d4e0b4c9cf35c9747a122e33d4c90135c970dfda4827abdc079ae35a1ec6314bcf8c0cd725c4086f5111ec8064b37e6a00a0c11ce600b98d70c50d65a030f0ae69cf65aa9ec869444e7c60efad35c24973f5011a55d3d0,0x6a417224b2baf559ac3b6526ca6d966ba179735e716d056b7fed2400b3c00c993ca87c2ab3a09a7a291ff287986d8a93fd536e5a830f812d7d945a226be024f0ffd79e9ae4b92ce2cc0273273de665aab2b5b9fe828d78ffcf08d4d543d8b029b25a8efd611b28b65268cbc86bf5e45f866824790e1785a2c26b69112300d595,0x1209228e]) (by decide+kernel)
def stopd8_13:=stops 40 [0x4ba0242c8e90610689e4fe113f288090b23a219118911e3c3c786863b081a01b6bf8447bf009b10d224428812e8090b23a41887b1221a81511fdefc22fef7e0136274418338ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1017 3465 [0x7069d4667bf654015b78a8efea93d04192e149cf11fa8af905c9ec01c734a96c41f40060c6bd32ad97dbccb408cc4c3613d1c334932e03fc05dc2015b022754459ea4ff39d4f64137acbad406361fe4fa6b92e24b38ff140586103f99c6bef88f673d2933e3234225559cb27d07f92e6ba10852cf6490125cd70198c47a94673,0xe312275ecec169e9bfcd70401430035e0d12e90c7258211a66c64e0d0faa680a1e10b4984d9d180436582a4787aa9fed219a1e55298048609c6cfa594f48d4d54024342ac625ee23d1176ace583fc9cf25cd70a36cba289a4b2a0ff94d655a54477f492419b685b995a1f3ed008cc7a386e6794c1fe2d1e136306b1816002ee7,0xff58e237c878876290d556a35e487c66ff0c49c545a51c37a94d305021fbfc42c970a4abc5957fa98ccb554669ea9fa88d7b85a1ba2f01e73b9278a9c11de0a37fc96451802560e4251bfe4928e2b6d05298b3d4f616aa27d937f8028603c8eca3d24134e61a928f64c62dfe0802e748a495372aa494c5298a4d5e24eff29d65,0xd94e19a84710ee89dfe0a0357943353d505adea478ee242a4ea1aa9caa68f54345549aba3aa9aabfd4c23802b6655199ef0077cee11c4714ad677f8488f64243c43ba9a9470056c2fa8078885699e30ac62246324dfe089f424209a24ff5b55d58c4121e985ebbffd05254cf16545bfc4eeb8f87a1d8a49147c11783477f8266,0xc928908e1bd324dc669a64b2410050c7b889b66c130945b9245211c96480a129473dd2388444020c8628c4253182e65661ef9c069d1822e217d0935f217a9401a7111f870ec09b5a4449d05760231c5cc631bf044734e210818c42ef729211c174798c707dc15200ff82631bf8bdd38a7d38e0fb81a93d904c07dc12488ec293,0x84122739ef192099eb42cd8846f01a77a4a66e12a4125377273b3b603ce12f2b53b5036845eb53761ca66b9244778472440095844a996bd0939d7ba935]) (by decide+kernel)
def stopd8_14:=stops 40 [0x7bf0881e2bf803c9ff8881bf1e87f348096fb48fee817f7f72c8e8ff3d09777f6c807a806dafe111efc021a42880be21d3818b0c7a060193082e04e47f0841a2013f3a50fbf502420d128ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1286 3620 [0xe802b63dce7128196ca25b4156603be773de2aadb42e2acc4e06a0060c1eeee4922a6ac2a4b86f192a57f80c9934d2555d530d76cb92a5085ff25c2e948d4ad4b544a53f64ad64e551d54554d46556600a1a401af4867b65d2f44c912d8eb4ea5ac619ad98fc63b426c9147c05c3704c66017790b022b4c609e9ee21d889366f,0x48af711358cb34fd77a108d74e25e8a46dc95207fe546246f18afe6803ec8e719ca17a321f9cdcd774050c01f69275c912383f3c7a388e8c00fb09087f87af6b1abcf2fee28060ca4662004adea25d242a95000ada3067f99a892a263314d6565440095a5002e6b6e6b0aa1c0d381b2e7a98148f22d14295b67ea6fb401d71ef,0x24448b4e4a0d293a9aaa3fe9cc28c719f14a54f4371c5306b784956725988370911e95a806120b4c14738a16844c6705e2f942b5f433537375927592f8c578600f38511258713c6e26de9422560d6b06eaecbcf649244c90522673c922c4cafdde9ce6001e058e25adc359cef003b217cecc5257f45d6ef10815aea458388ed6,0x34d16bb0d0dc400a1866293d1047006bc2842673710867004064c9716ba254b39499209f208d348ada6e84172e015f2408ce49f44717d228003ec00af8424f5af29c142c44bde11c98c1610a91e76a7aaea7bf9c123524476a7a12aaa2926aecc30077c3b882c715d29c60a137306b994d477f78c72411ef215105ebec64a724,0xf225f038deafddd6dc21ac9e266d3be53affda7c93ea66e4a38ef004ac62a22814a7335641e627c8cc9e712724f5336a49457e3bf980b98442a0a793cf2e9ea6a4afc109f3549cdc29aaa444b6438d6495010b3bd34c4d294d34c04fc99ca7ae6e0286f19a24c4619912b81c671b86bb8013f4a60406d72548a693243957a447,0x94a99a9daa7ab0ab4a846b4534c4127c6d359a38d5bdb11b67f6b7ac8a9ba6984fee025f0931386644de226b038fe1c7b4ea9ba61af60bc21bc038606774a6814b5f58150899c0e3ba55444c648ef1de8f28cbb27ba69a05ed455cd42263038e68758c7442047ba6492323be303847125424643e7a98cb481b60a6fb43563556,0x96d1ba0c98cc99fa391e0dc360c0b67f725461b89d56154d70917aa534c9e7910a8ab7ab8abfac0a942d97b592f3704071d8d6697b5826c6ada49a493af9d793709fec05ee1262f0cc89ec44ee1c8b0e43930717d26e1afe0bc21cc03a6067b266aa8fd51d40dbaa887fc77894629706b4aa04c56089cc0e4184d347a264a1c2,0x58344065819782dd775422830e4b8f358d48a63c4c4239c47ba3d92c798aa37515d58d4d8472c542539209ed477c7a7251eb94904c5548ef3611ca9523c02fac57298a8deafeb1eb3aa150d3de9d358d6c7eda75a00ef877ab5cd5109ffc05961227f21c930ee3c6a1b0e1d08772b067f0c7106e1211c4cd3556558547f5f451,0x3dc29eaa1fd4156a8]) (by decide+kernel)
def stopd8_15:=stops 40 [0xd2fe916f28bfbf78240cb4408591d231f8c4706157a343ea4313251ab8311c185568d0bd8c470660468705224c86092a341d24302953f844009fa042c2a6bb994877e5d208b4319841f7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 1295 1832 [0x1e1fb9c4f0ec1fafe310a4ef8a6dc00ec18b9d73b73dafc012b1dff8f0dcef3c33083ddde1ad78c5bc0452e90dc3c2309e17853bc0d6ac18b582293126e31c3c2b0784e478463c1f73fb9e0d998ef14e21026b868228f098782e16094f04c6e1e07b9cf70dc3c0b467aef4211ae71c42780ef644dcf00c077fe0228b08f6437,0xda16660883007d90ef8cd1e3990bd11ccb3a0a19801f6108003b0ebba01f60b4f27dbcf1bc792d087f047046609c713a800fb05a793cf1ac1e33b5dbc3c631e2f8405a78401f641e2d843c57078a63c4f065cdf6278787e0478563d8f03c231e25843c3b07bc0d02c90003c784e3d3dcf11c7bc01df01e018770f10c08f73c0b,0x3cc701ba2130070035e198279863d006bc086e2023b2937c86851b83cbf0b5d4b3cbb1e5b8f2cc20f2bcefa70401af1ae81d3d89e559a39ccd77401431e5391e51909971ade1e4f85f59afed00a184f13c9b1b405e60f25c792604ad1decf23c007d93c3c8b23c871e418f1fc78f63c774627a000f01adb8c5cc059be003b2c7,0x797a1e778f3ac5b0751e2f8f48c7a3e0f46c7a2e04f44c7a1e39971470bcafd4b136f71973b9a1b791518733d6fe3b428ec110e4ff6a339cdb3392f1e7b8f3cc72ae3d0b6b3ab71e8385183ef5cf40d1893c2d5c1cf3fc1e7d813cf71e798f3bc79d612bff76f40ba79ced679c6f627a3d0e1e6f9079b63cd71e698f33c07996,0x8f27ce80b38f18c810f5ddec60b1969730b796ecfee1eb991ca38eb9c758e35c0f5bc2f51eb583d6716f3d631eaf8f79a787ab641eab8474f54dacf53dec4f0e4ac1c3d4b739ee08318ef3d47274dce73d437a3a022faff4d7b683263b08af413d3f0eca2df35a0b47a763d371e9980e1b8ef3d2f1e95857af6ef9e93bc669c9,0x39c661c958f3dc79e6778813dbb1edb8f6cc7b5e0042c2106e73806d638071b7d8d6ec65d6317b180582ce3213dab1ed391ed1a5cf67daf3d9b6b85006027f04c7e022a70e69825069ecb8f64c0e658f11be6340a3f3a1116016703418f63c7b163d87021b88f60c7b3d7f0af0f5eceff8ad3d631eaf8f3dc79e63d0042c013f,0x6e9c392b1ed98f6bcbd424227a107c66010ff8251c47c361983a12cb79f1783e2b07c4e11f118f4e60c1f0f80f86c0c66b10c70f85ce8473d3e131f078518ef0f82c7c0e0f80c07bfe3dfb086e3bcf7dc7be610223deb03a6c0d9ef784333deb03a081409ef38f78c07bbef62781eed8f75c7ba63dcf1ee58f71c1ee18f6fca3,0xe6b97f3793da7cbe77ee46f86d0a431f138f80cccf70c7b7e0f51c2e9ccb8bd7a1f2d9de72563997074798e27371e3b9d85b9907fc3e572c710881dd691c10dcf85c7ca63e4f02210a33dc40eeb03e4b20f91cef56f013ce706fcd16f47b763db707a86f4457fec4f111e86e72560e7c863e3f07c7611373d5307c6e077f3b78,0x3e8f0500e024704c8624a3115988abc39be1cdb1f458fa1de137cb68148e4111e5fc1a1c7c663e1f1ef98f7bc7b163d871eb383d2f1e958f3ec5fe9eb38fa0cef3e7f1e7d8dcf32c797602471e5589cec79463c7b1e3797f0b771e338f9ec7cee3e731f378f9ac8e7667cd6372f4ef3e67079c63e6320c03c259ce057fb22ab0,0x5a14963e2b1f0384f72c7b8e5e8e9e8785a2d9e3f99c2dec7dde0fbac7dce13ee33339331b9f359de1f6f8f53c1f6d815fecfb5cefd60d392b23d0f03bcfb4de8747d9e3ecb1f638fb0c7d7e3ebb1f5b8facc7d5e3fe7d56373e571f278f91c7c6e3cfb1f538fa8c7d3e00c2c701e37d31b7f8d6fc65e6317f1f4d8fa5c7d26,0x3f1f461b9f798f9bc7e363f170cc779eef85392cf61325a324e69f89977ed04f82c7aee0f44c23bc404e86742e0c7e1e3f0b1f838fc0c11c38131b818cbdca30991c222bb0e73bc0685278224d6e90bd7466799ee64e7e3c835b85bfb59ff393301f7f8dcfbec7dee3ef31b9f35a3048adc39c6f]) (by decide+kernel)
def stopd8_16:=stops 40 [0xa3448809032d7fb48fee817f7f72c4e90fd1c742628e3a145406dafe111efc026c4348910a204ba025fdd425dc6941601ae7f12d3dbfd9c01b6bfbdf8440f15fdefc02ffb16fe8bf9a18ef]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1369 2513 [0xa70faec07fc779fa3803b31c0f8fd0cbd8179811fd405ac7e7e0fcec01f604373c07c5e3e0f08f43d1707e6e3f330825d0b871f978ffa18e2489b4bb4372c14ae010746679ae96336e7fcfcac06f187ce61022074d847123fe51c3f271f9191f298102518a583ea89134a5da06e38294c001e47bee013607fddee89e69a5936f,0xf74c26c0e4ec7ea63f4f1f818fbdc1f5f8f9dc07fcf92c7c763f7f1fbd90999ef37071ae18cc0c63063f771fb98fdbc7ed6301316758280b00fb848db4c34fd9c7ec63f5f2704e2c1ba60d97014b60225c02d6068b1ee783d6b7a1e8d8f3fc1fad8fd5c23de333cdb201f73bc9e538f21ce80b582e2c78d63f531fa78fd2c73,0xbb3a1f878fbec8fb2c7cf604091c71246da61a089c78375c14be41eed8f63c1e9e998f47c9479e6fa5927916b7a0b8f239371fa98fd3c7f6e3fb31fd7a3c3fab01fd38d9fd18fd4c7e9e3f2f11e7e4e3f1f1f858fb1c46813dc3dd77a06c47f3e3f9b23741fcb8387f2674e4ec20fd2c6e09fc78fe2c7e0e3ec3461fc3847f06,0x21900fce89cd900ec806e40332017900ac804e48046401f200d9005c80264ef25d003c8016400720018fffc1ffd8ffdc7fe63fef1ff5835c718c38bc7c16778a03cef0c971ff38ff8c7fbe3fdb1feb8ff4c7f9e3fcb064bb6d68b4d84e7d19dfc04e6c7f463ecf06ed847a46102e01726393708ff1c1ba8cf607f8647f7e03f,0x1169f0274e77820459021c24083080fe407b3a80ee40731d498406f2406b2046fd080ce05e88afc55e21f3012b2efe26fc79ce55c57e8e4ac1fd35c58095bbf880c61405f202d9015c80a63ed30809e404b3bd08042c1ae58c62c22cf7000781226d2ed0413a306ef9de00764738cce4bcbd3ed320e4ac808e778021610846ba,0xcf206583040c71e9ce81864e23d040bf0e808ee4017060a05d8379c7fde0ff3c0316045a05b902cc815e04e77507a1d4b8042c815640a70cd01dc80ce404f202580e4ac732e0dd462bc328134600f39004c0890b69668b5184eac81461113306f18ffac1fe583f1d97a409f0a04d8042c203984097008a05024d188457a811e,0xc804e3fff003c64207dbd10903dcea103cdea04d8ea6c0a0778101fc37e80ae8c66081d67403e320118ffec009d9039d19e8021635a02986606502e00f6c67a00f88f89d7837bc7fee0ff5c025e1585e081c6102725e1081be0e31036c3a206b9d040216101ec1f6999805de401b52ad0deb1ff983fd300778671034ce882f04,0xe9d51901bc80c623c032f20199002c37f3dfce206b92059902bce9ea0918ea7c80d60411f202f86626b9e318f2411b208b95dd0ca06d1803be402f0ee27b4a35044c821e410b463a227660df320038ff6c47e3bfbe339d1ea410708f7a043a31bf19820459388206400ef900ac207f9d400311ff3a04f8010b1ad016c33100e8,0x318af120b18671802e610133c4efc044f9057c2d7482b64157212580256047a232c11cd241530829e414b09051c21050c827e413b082568c408f16e11c67000f1e860d8508676f77c048c826e8c66276eb70efe9e02468d026b9ea4133209792b7412b023d56f45b8208e0b100ffc806e400f0031e13de0ea09385a073840b71,0xe106cc8106bdce906addf8330441a704f3e41672739a0c2f209d8cfd26db7484247ba41ea0d19067c833610ef8cd63ad20cbabf52cf4012b2e62adfea0958b76711064c831e363bf9a7a0c59061c3ea71deade03cd089e830611cd38bd4e25ae0920bf8417b20bb8482e63d482de416b20b390095a31024c73579e980d8012b0,0xb0840ed683c641a72033bd2f3e371d5380388a0b78dc2c31822eed050ded22d16af09e39080c226e8cefd3884212735a0ef920ff97ba0fd841f7083e68c1efc41ef0cd07ac83ce1078c13d1905ad18830c33209fade0ba49a2d5613c3083be41db20eb9deef1064c7ba0e9850839e420e5920e3b3e83261070c837e41bb0836,0x423b211b908cc845e0f4e75dfb3041eb1ef3481b7422b211386611c41e71ef35df8a1118f4421f0884362dd085c84261083c0cc39930a39fbf42]) (by decide+kernel)
def stopd8_17:=stops 40 [0xd0e4587451a13d22c1429fc223df804d8869122025fd02160915dc8a43bf1010e8fefbc2acfe53a6f2393fbbf77f7bf7413a9e267f69efc3b57f7bf08bfbdf804d89d1060d0d13a33f40a37f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1198 552 [0x6eff5a0cb9bf4197204d844778909bc213d3841734b04265f0186e414721358efd099c84c6198241ef15f9ef35df89ca397a9025ba12f9096c212b9094c849e424b1e8732642123b9d334243241b9cc984e387aa63aab1c9580eadc1788934e0ac1b87bd2f27167f84235e6b8932d8929c7a3a2e16b309e58108fc213b74dbf3,0xbf6b41f302d06cc833611bff50ef39d074c0740bdb47a82ee142bb214a1a9133199d0a0a5bd1d1b215b842b33c0d0efd0abc242ab1ce09027dcc4854e8cf4efc42a308ef429f204b7408853613589093c835e108da10429709dfa104293219a5ea14790a2c8359b42872141909fc73ad67aee668496427b213ba3109cde82835,0x62e43132161bd430f218590c1c860647b821618f521558427f33425b20fb906dc085fe3677e217db5a0c9877a17b90bcc858619a12b842ef21758501adefbcefd0b9c85c642df1f1d8eaec2ee82f637137a216d842d7272d869dd053de8e8f90b4c859e42cb1df8b5b84f3c1bee05a42c70210b0c1ce090a6c8516166284a642,0x3271e8f7b50a420f08830e10f8fc87dc37177a6326301f332d037bca07cbe37dc47a3a46044f5c1bf63df2ba34856a19190c6c331423306d77e9061c20fd8431f20f79ad060dea0aba5a5cc45746fa825eb796e8431b07387b18933108bc1dfa0fd9072c3bd074c7b2d036f23d097c80de5186d20417f2704415302d7613d308,0xe958dd0d3c21a58434721a1a33d25c04f9c8456421720c583e431d5f80c65c5e562d0708749c2d7e13db0fba163bd7bda867e433b0858e42af2143842272421308f50cdc084ce423b20c5911a0415b2739a41330dbaf7431b7a2199b5a197907fc218d846b10a0c84c6108dc83fe41cf2711df8bd42195b5a0c9877a1918424,0x30af706339fbf66728e1077d19ebbd0846ba704785a21d190e7c873643972439321b791f419de0634e438f21c58f474cc870e4383086fe10dec86ee050dcc86de3d0fa0c7cb64738cc47a8dcf96cef4098d182f3322d13168792135d0dac7a3a5e05b1c09f784fac21b39d13e721b18435f0a1ad99a435721a99de210633e47a,0x7f62f4d83410d1cefd43f721f9921f79dcfa1f58f741df086ae043e7087c6411c4216cf09fd810f7c21ed90f5c18a1e98435357e3bed4343204b90f3de8f7b51ea43cb7bbbd08c6bc22d1b1e8e9d804fdc2f7b4f743b721e3921e190efc90eecef031ab179b8b45c7a3a6e16cb09f9908143b702876643af243ab3bea1d38432,0x42f0221581109c0820876e3d42ff21cd9d4e21f3908846f41107c0890ebc6b437708420441b3a844177a21f790f8c220981043ab1dfa1b9a31022079d04214031e8881642bc440733890efc7a86de19acf8f8869656841674440346205d043eb097a715e21d3f0b6984ffc87fe67113b21e599a1dd90e9c8fa0c7cb60dd088c8,0x99a140f0b47a77f10886da3ae2fbf85e993c48d80701863827a0a471068efe17a64f488a643d308b403cc2f4c77fb783bfac677c889ef69df689e090e8c86fe10d7d1e7a85eee74403087de88961118d981111c2221823818910fc88764437463a280e899a90c5c8866439f21bd8435b33f78d93410d3c3bfb1887de87e6044,0x5389d0bbed108e7335c58efb4031b782bf59afed3bed2de03acc32ded3d2235844672231877d117c2445b1c7146286db6e50460d016893358682c1786efe93c599dfc77d222b9]) (by decide+kernel)
def stopd8_18:=stops 40 [0x51025c900243b11fc227e51010a0a217886b053e0e3c036d7f7bf0881e2bfbdf804d89d1060d0d224428812e809032d10244f96470b058a344c645933d1a0cd4425489d22d811a14b2cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1288 4379 [0xf39b4a38257a5a810edc9695e76f7646695be756cecdd69fb4025613cb75a1c9e725bf018cafcb7042ddb41a08979dba95f542217bc4d911b7a6d5adb375cfb49f5fa9131482e4847398e1cdd5da604e005cc088115f2338c012b083399e28260e070533900476916ba10b0a09d2d0ae67a00958527cbbe31c1005cc6ba0167b,0x890196f4c9d7270b68a6a46d98c98c98c379a09eb91bf10ef914922e4d86d02d05eb98c4844054e1b35da2d2875e637e2480a1b79cfad3f6804aca4efe9e9929a609c60b7d1a57f3eb4140f3eb663bcf4139d5c6d7adbaebf3d9d1b3e364e70117d8e35731108135c266f1255843a860e0b05358244281e08af5b864e8d4e21d,0xe05fba5bf25274d1df4db430912368b279c96fe311ea104711e68be76e9828e76fd07a5edeb6926d7f4e353be455595c2b4cc3c182bfd94158152c45ae1d470b6d8505d2ef889f8383c14de52f959a3953b5117334bd08dc5e02db99a1fd5b5277b35abb0bf32409238a335c637f27b05929211a102f701d68d268738e262831,0xdf93ef3b7243922ebf24d69c4210ceaccd93e8df8ef9483a42cf64918e48486b9049f5bf35e5a9f0de72a0687c4778a44259ed5e14178153c4ce625df0e17053989d4d6b9d5559c2ed903c82dbfefcf46baa93bfa1542fec987a57e840d55d4f51996e9bf14f9a3bd7567992afb730b6871df5fa72bf1d4b0709b8b18ce1268c,0xab8753d29822dbe141b070f837fc053d808b300a38f7828aadac8dfbca916acc8a9b2ebecfac63b93c383af516028e0c035caa609cf05c293ac168ea83de71de0b4a81c0f81eb0d0657b030f0af45066022f133b8051c45b61d53493dfc77c386c14ee4354d55750573bbc16dfb7aa895becaa93c1a9542ffd23c2a57f18ba08,0xe88274696234da703283b0095e01d5b0b718507c1c460a7f0007a6d50a3d478d1f70d4413c5969a88180e169693a94aa69a3dcd922cf78be52953f58c8d08f71126accd824eb13da8df8ef589a0875ca70003c099b500b1369616e174a92a2daa622f4f784a6f2b6696d72db05bd7b4cc7c0ca660562e97141b8022f0116f90e,0x6594cbe335e1803ce445de1d77214334a1143495d842bee092ef128e06088163ae60450bc00761bff97dc919a529b778840ad7522c1d6b1b1bf892719cfbeeef4211ae9c4bd094028564c5de91c52c22eb03ade04f6477c6235c0509c2f795245ce3d1d6b00a13901f1d5f07138518ce3d682060596b6b7e4eb0c24f55559d45,0x544c98cf72240619a724e73dc5246b0519bbcedcbe4d75f6494e2468ca7454c4d26ec93cfef29c61794ad4d9b0636da6b3b7da48987176080d38bd0c5a5601f6507e056706439da148bec3b1616eb0a1fa4451c1c560a83489bb27a3b060143702c4ca62a7ba523d2388475ec42ace20661223d900c24173182c110bed143767,0x2f4ff552eca71c3534cf5410bcfb3b7185086056f064599d2d48bfc3b1e0e2f0543a54873c8efbee492a4c]) (by decide+kernel)
def stopd8_19:=stops 40 [0xa7410920418e8d28204d13f844e89f9440419689ba3c6478b88a9065e3f844009fa4428812e80ad220015e13a4fefbe81fca04de4be1c405ba8d485fc22002fd078aa342cabff44345fa048ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1313 4551 [0xe335285ea5957538a4c6ac3da0cd13ee9c2f4b1699b9a42b5c423070ecbadc9d60a1b9d0e370547823886608211cd7843447bbb319a51155636821bc9ee10ad52e820e144354c44833da2c0d146cd3046b3c25a2877894622f471697b989423804bb20c8f30a91818764d6fee01c660a8b04d15d04b798c147b8879449f30b70,0xa72f20ec181d1447071f82a5def11e88518b6b56f6a3dc2425d3d4c8f52f94ad53555556c6e20d1de7bca447b4f5322d19051263466852951535908c69b4d5a9ab8350ef17b8866e8ee200dbc00ad8d76c18dfbde319969b8a12c01b780324c3bbba918581d9b7ba70510c1c760a9303a208e6b0dd9a8f704d3924888552d51c,0xaf1bca69918b8f476ac028ae041b5444eb450a3d31cb0c719c74512c3ee2877a919827b9ae122f5021756e7c4e234f7109d2cb85167da0af78af74cfb4e72f53354154351ad5b54919c0ac67bca36948d3a1abb357d6afcd10743513ee73da8dc69ae9af18d77c18e38c70c28060d22af2f2b5c04b4ec509e00f5c461e1d9f09,0xa64119381dc30edf89163b56916fb028ce0e4b3bc509a2bdd086339fbf673ebbd0846b9c7129f476ec85bdc28c624911ff4d3cdda1af98c76c99191876dd2487239de4a94087fd34d34738324fa93327683310d7bc63ae0bd4c8b51c5a868d1af2463e1db302de60517c28b625d0515d21c8677923229de06bd60c74c118d81d,0x58395c7b882f39e49f7ff552552d4370da544f42458813dce388f7e4394c12239c4750661b2a88b4c4088689a69ad669a8cd78650ae08cac3b8e16ff0a35a7df114b0727af5472fa7ea82a1ba3aca68079c0aeaecbcf5f26c6bb46af7e752dd59d6c626142d52bdca06c673b7f24898cd19acb2ed65dba03453884235e310650,0x1bf84c637f17ba714fa71c1f705c66335e4f6538bde549197a4f6404a2ecad5375869ee4ea52a7a7eaa6a38ac7abede740ac28d5b491198af74e20ca17def0583b9ef78c660a398397c00078b569e9ee7eaa6a38ab30056c0e6a3bfbe44d634660942d851bc1cb60bce7924335e4fbe11afa9aa3359f1f1b5558852e8c7198ee,0x98df13d9039ad25f2ec1a5c1f97aa6a594d34f88a9a6af6f00d4d32f5b16b7a4910d34944267b4b312470921a46c6c362e90398d25e9a6ee41a4c1fc895414a39ee1251c98282c8cdc3bae30a13ad45b2751094e5132633dc8240e422491282985f503502116a5817b23330ee9814774a114f065f42453e6a21420aee317bca9,0xc2e0e149b26a8e2a1196069b4a61fcbb0693269a6993a81fc2adfa9b6d39da95b5786beed93db70351cc78105c6fae35fb18ef86f96a79d943980c4c4d261a570847839ec118e427cf2ce46f87e3ea61cde94c64977af221a60fd362ca698a76037916a6997af8b5cd2324d1e1e0f0eed8525c28f610d31ba873b8230c1343a5,0xc9377ae46a2e50f602bb11af8785c2e16149f37ac9a80cf801a733428c0bc6e97a2e1435a4bcae7c42b2ec1a5d298ccf4516d1b825af6765aa635e1f7ff5d596d80f384beec6f7ad4d01f78c78c5afe2d572154a50ee7698899739e5cedee1a1ec335ff19a192d7628ba6801a7332c4f1625a4c43c621690a18d25e991ad8784,0x98899739e5e4df0da1ec302631c2f8dc9c63ce303316c18b56]) (by decide+kernel)
def stopd8_20:=stops 40 [0x58511a11f43cd288d049945fddf9c49fc6241efc21fe12e013f1e9046e059c036d7f7bf0881e2bfbdf804e88697f0973bc109fa38082ed1a0ff2041de8dfefde513010214746ac209d9021cd40a77f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 1673 4764 [0x9d3aa9f82a98273ba84f59a02164c67272be395b52cda5da7256399728c57871803ce90423630f0d85c3c29469351b750e7f4921f8ecbd305021fbfeddfcdf3da9abcd80d65c28ce4becc5f5e36ab1b538d72b9f22f01e73b52260c818ac607cce18c6e5630376b80576096496e6733c51fc7b418033e19883702c03271316ba,0x39c666c517fa1bfa6d0dcc94947a333947050b4475a0cc363291697ef4d392b706d399f12cdcbc668e35e200aec6bf3b7919f81ddf01cde066dc233c9fee53445a2214b3ac9f4dfde6b3399349b9d6264c35146ac8da21a053997612dc65b8537da69ccdb706ca42a94bca1ac497b18b61d85415f646ce1e1f07359dc8b89852,0xde2ace22a691319925e99212efd4ccb249b9e31b3c837f56d7ffb35cb0538d69da825ece2d8b2aabeafb236f0f1385c6c295ed954ffd50e8305539276c8ebadd79b2ceb59e6c97f94d564a18d2ec398c9881744a1abcb71e6e5cd4cbe315e191b58788c2e2e14ab64abbfdab2cd34bdc89b9634373ab731500f3825d97a626a3,0x14b7122d291b246a9f965339e54e6e8cd1055e55d90bd30b63d56a1f8ab2480d381269b11b9878ac0a598866ab265b2487e3b8cf533521a2008ac1b8601def7244374ef475ce3ac71ae0fa0077909a66e2573544695ab2a9472d864d2e092ec877ac40b493687438168374d3f57a989b3d09a6fccb54d458c72d823bce0dc520,0xaacbe6a37f412550be490976491e31a87aa129c7a5aa6a51e566aea8aa6935666ebad3b7302e72f6f16cb835f2c9a7c497e237b0f1985c8c2976289bef96ad82f965366afb64bc0069d2ec99ec20dc9249495258be5046e99eca656b28549950acce549d6552697e9ad3b6f00a0101a717b58b64c0a593439dc91bb878bc2e3e,0xa458a76fbe22b605f53d39d7d797685e20069c3b04acd302aaeab2a4fa72a8aafea25b53754155cdbc1b642f4cf5db7aa82d5f4a3e5515d189a9c47061e3b0290e976142d11571a53d5134cd6d692a256fd6312f642d864d464ce7d1de3156d2f9a1d1605a957582c955d766690ab7aae85b36f550f21da46fe1e370297e2ad,0x80f2c11a3bd1df70ef7a538c1727214c70a478b06982d11631a8d0e8f05558234cffc1a7c98482daa231537549553539c6f50373d435abd347642f4f776af81b9ebce0666387f1b9b8cd4d2480d38768b67c42375e574e26af3ff23430ef9a490fc760a618a7688afa605448eb02aba37846a01e745ac60d7cb26ab11c3878fc,0xae6b2a67559a11bfbcea8bf2d92f001a74bb1bb3114a54238fea2059cfa5fc634edec06c404069d1822eee7d1dfb0b958532c5fb4459d3e521504d4555d531e76c6cd585370b6a69f06de55a76ee47346fb1b7ebaabcebe6bef215a6e76373319abbd31eb269981d8bdccccb68c5ace225a4734946bb938d2bab142d2987143f,0x4c58a20c070e08d3de8f03877fc0b99814d30a498d269cad116f1f0d0e9305578235c026e06a34a4aa5aca63eafbd5ac7a69e56534d302fb4809ba445aa17aa0ac7a1a9e8a5b5675e71835f795567ea12d495ac935ad6f20d3b7f00f3817d8e20c6fc62f7716d3835f2c9acc026e24c311a58780c2e5e14cf188df7c45ade8e2,0x8df48b5d2632a0d4dd3868cc3286a28e237db89e88062c220af9d9d99e80c58dc03a5d20dba8c135d271205de89accf48c4a379cdd0ca335e2e8782c0a6b8d66fbe22e6529ea617c9212ed390035646de79bd934ee0c8e69c7a3ef9521da4834966f3944d373f7a63de303f17bda3cb6ac5ad62a9a57b4b56ebcbd695d78c269,0x526338f4c32dca947388f708e7a0b6c5a1b1e705ed9af52c9aecce7be6144d99ac32dca1bb71319e8951ef408850434ee49410e9f02d12a59c7a889ea3714b41f32887005feb79e8f21adc3a6c156e08e327fb1407e74cd1e8ef0dc1408ad7528485874b8392a59c5aa9619b820532619c66bcf43704e79d7112c661b9ec430,0x5a68edf0da9f39ab2c70de8f4467c11de1113ce99ca3d401de107f20759934a54609ae7a84fa14db13639331003bc22a60eaf02d34c8d6932d4d38cf412861a8420c7ec8f41e4b1baf7126fef1c6fe250cb5674d426e8ef4c7dc6e532e288b0243bdcf41e471b875382aec11ce02af035383da2a39d1af34a08af7c235107518,0x433755a1e878559aedb4f6db5f83cee0eaf0075b99d324d956d2dda0c80622aa7faa44c969814cd2c9b181f304c10c0c66bcf4ae4c3339e75c96499633c537c7b10c23cd22d7467c620b6cc674c99650b4ad6c864fb0f411bfde396d9c90f10ec57c866b9ea4c94d30976946d4f9aac35c36bc6d89]) (by decide+kernel)
def stopd8_21:=stops 40 [0x1e03811d0fe29e1fbd6055203f47f7bf0881e2bf80489ff8e814d3fbfb0b53f9d69ec38c7f7bf08bfbdf804e88697f48516f69eff9144f1b3fbbf6ff7bf08d28808fed3fb84f945fdfbb7fac28f7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 1663 4972 [0x92ad140f387663bcf4139d1c95810e55c260d52dadab53aad3ae3039cb51ea78afd1cd797b2c35cf5e2815ae533e16511e0092d6f3d1e4f5b81d6604e730075d8016f0561823dc9fec4e6f09cd617a9cce4e6309cbe49c56c4326cb0499e11e7b15f8a719396c0b14e5727299393c9c96221a4a3477a71d9382c9c069005bdea,0x21604ed71dcb59860f3f83afc09da667169d9e7410bd271d80eb1c1849ea76593b1c276193afc9d764eb727598221a4a353abc9d564ea727518eb8cb396a74f947ed03271c498df9c6e9613203182384b6bc9d364e97012593a4c4d9e24d31e8f298afc539c9d1e4e8b047d805bc0d5649d0e13a0c9cfe0da73d939ddac4896,0xa1ea88fb5e7db51336d5a6aadf439331b9c958e65c756e2c9a5e034e3d0c82c5b6e3703a5aef5cae7c03ce0fd278584f072781814eff0212ad77a11903845b663d1e570021614ef09df613bdc2f53bcc9dde13bac938ad8864da60935c23d060042c29d64ee702d277193b7c276d8255a75ce4e3b27078245ea04c1adab4ed9a,0x871a8edda84641e116dd8f4796c478a7b9020a7a1830d48f49e7e3d096689e7613cdc2f53ccc9e5e3b86a4e2b621a79584f277a3d1623c53cc1d86058fba787895689db61393c9c7e4e13048bd4122d4f23278fa3d3c6c3314f17366d4c5adab458c72d936393c4c4dae6724db03d0e4f0f33255a8509c96368039c127aceb16,0xdbf14d18a24c0926f711e8f2f8429fe0ecb0563823fc03de06af273d13d6c770d4082da0d3d5c908f4986629f60ec702d112d4f0f12cd4ee327679395c9c8e4e1b2703a401ef7a83d06d9a0b4f53218e5b26db027a799c1e8f09e1e11ce0cc4edf3a9ca64e4309c2e0f255fa1e90ed16da8ef4f4b7adfd1ee9e86127a3904ab4,0x868196e31095b80946a127bb8936a7b993dbcbd1b26f6cd4f6b02d3d9c9ec645b8606d93718238b0f4b809bc27af9279f93c6c49b442c754f2309dfe4ef71ebb93adc9cf64e6b27158b01c9bd6120b7a2d9b632d864dbe198767816cf189d664e7727139379c59a9bfa37f420966a21d6acf9bdbb439b3086e9ef4c84c609612,0x727d193e7d18cc540c1da6058c153e6c8aa2783bde9d864e8327198137dc3bfa93e5d19e89af68ea7c98169f1e4f8b206d86ea6f53e1c8408acad93758411e6327c184f7f00778104f430714109e0613afc9cfe138bc09be63d4f7b124d6c5a4dce238f0f4d813c7ccc926f389df64ebb09cde00e71af969bdef7c483c04a37e,0x5c0b676f513c2dce9d964e87271b8d7a6ff8f7d3e5dea7efa3d3f6c9fae4fd3065b4fcf0a7e588d53f1de89f2e427bda3d3ddc3314cdad734585b26ef33926f81e6b7b849aae7427638da00e76bc4dfb7bfe89e461251b15b53f0c196d3efc86eec27cba312cf5a09f7613edc9f66ed5a28dd5de89f5e49f560b621823cce4fa,0x375b19b1837114d5802770cce72b971e86e09cea016d7112c66ce6e7b418483802df280385ae8500324fff221c6dd8d46e8974ffb27fb93fcc9fde494f68ce716dbe78d104230ccd81c190b8de3f6e092e26f70d53803b7c025e1057ce2cc04bc20fd3fac6e01db64fe71cf6e95c7f5d3f8c0bd3b46a56c430479bc478a8383b,0xff84fef0ee51c503f2503b06ea339c66725642f51c978429ad6a9b24b41674d74de59baf8cd9dccd78802771afeede472e43d463703b6c25037077382b4c12164ff6a066502f28159409c0a735ab690db6706dd6dceda928118b0ac66c6429407ca036126fb0cc8e4c0f4f8dc3b8c159e5017016fb5c50132500f0a961a47146,0xf08e7aa635a86f60d00fdc715e0b73c4dfe01bf02a26f78c447c9aae70502f4b35e27fbbdf3d504f2825999add23f9ea08e56377e0483dc8f4e21d62ef62d671f1cf175628218150f1da87a84d8a0565189fe608f1221a6a5d93437637a64362dcb330a25c0a1613d07a9c8542c1dd61d090f2b06b322a9ef503b28139403c27,0xdb0d3ae686c26322308b75c001e111d18498c1236105424c2847bd07adca116013b0201de650872841a34ad6ba83fa3219699cb7af686ece1321f16e984a6bc513603731e83d56151701dde0ad70489841adcdea73a81f940cca0261400daf4ffb0233507b250772839941bca0d6506728319417c07ee505b00df9415c0a0a68,0xab0f5f942eca16e10a8f8248c044e06bb2859bdc150bb50bd4a15e7527b18ad5104e60c3ee2215693734b5dab376a3fb68cc39b72710846bf329b7144f802d7223a70f5d80ef302855adc0ef70044e0adf2853bdc4172bd538b9822678e304f08338cc546c001e091f1ee250a31e805860509f284d85ae9425dee9ebe2c56166,0x3c28858510728819287fb5d43eca1ee50f300e587adca1de1bf892719efad3aaf7143ade9ce75ad662fdf5fe9af6c433dc457a0a873811527077d8168e38a1c6f74f6b152a6c36322f016ef88ebc3d8610a9193bc50df0a1b650d728699433c9eceab550cb0d0b506ede361719e58c8aca18e50c3016b942fc60a645bb6f7023,0x505328c8f4f7327b78fd5ff569da428d9b5b6b37366f54deb1a770e0e6ec8ddcc6c3e33cf19198c15c5efe45bd62de314dd8a28c063e2703208ecc3d8e0454ac1dfe0ae304938072c0d7e1bfa829bdf1d5448c2a23e511b42ed51172889944]) (by decide+kernel)
def stopd8_22:=stops 40 [0xf6e613f7bb989fbddde4fdef4527e20a9ebcf8440f1009f84118ff503f7307f7f730feff450ffb0227fc03188275074208bc7f08803a27e3e23c844508f1f10ee046c7f084306013f8b511663f9a08bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 1489 1776 [0x3ca29607b4ca28e373d5143289f925d38447fa99c60513b23de8b16428b205002b6362b0647e49dc513711e181edb0a2768c47a8b060dd44dd188f47b4c1ba7bb926419414c7a8457f213f83f271f8f8ee2c850e30286f942cc8d88c646e0be0c82def16f39429c2411db87b2c21a56a84b848144cc8512f7ba291944aca24e9,0x2426a8c39460c7bc6239d9165c852e0e7517f06c66d79923801831ae4ba709c1c11e981eef28bd9386e7b80828bb85ea0146ba10a2e6451c45933471081011d0f738457b8974e41b8945bc6b828b585ea1450ca27e1338c9459c3ee99c611163c851e458328b19457ca2b611b178c90c0a2ae5aea2a608f2c478e1ee30f6f945,0x1c33b97b42baca37e14062919ed83729c31ee0a8dd8f41051b70a1084dc092f28d985ae946bc2a32dc0d8fc192784003c88f8c1b80f1bdd46ac28d3bd07bfca346371660db7519f4695ad7519b09ef666990e041518728c18f4f70dc1166c85361465ca3260d8dc1925823d703de6518f28c58000f1ea6218f8bc7bc400ad877,0x6c8633df192b8b7cc6e28f7851eb6bd479daea3c629c7145580cadee091f788fac0f8787c2c6ea3be51db0f7f9475d96b42bbc126601eb036186fe9c41baf71474de9ce1b9eeb5fe9ae1b863efefa8e7bd1f0706f9734169472c1bfba45a3217a9471ce8a3dc1107c214f92374e73483ad774a29c026d88f9c0f818dccc1a1c5,0x927bf84c8b22d790acc1f9d8364b192f812dfb0007bdc084cc82a2689b95b42bdc127606c720547e9485c0b46d0cb1aa426520f4695ad7520b022d590aac1f9783647064b62df7047e607c4c2934cc7a0a39651bf028d784a3c52077ba6998437f4d330245a7221190a8c81f63f2b245a32901947fca3f651f773a8f9bdcddec,0x6daea4b6f766099268c0f980c18de0c67de30630cca74c00cd846719b42d000f049f801db2f710060c25257020a4a6524f0b5d29259463c27c184c8f08b664427215b903fc7e7e0e6fc8ddfc6c9e33eb19318c17c25bfe29cf145780a1dee04afe213347ea48e52430a47e523b291b948cca45e522b29139488ca43e521b28c5,0x4a18053c0d963dea4f6f71e73d1408b3aa32641f9b8149dc29f1649936489f1eff7489ce110bc20e98410723f470cc39cb2108d74e7329d714598019b232c68293988fec3e36b732968029e0aff293784f870992e116dc885642bb20818fd0c8e70c808fdc3e2e1340dca9a03b60afb7ba018319f78526b0a9339498c292f807,0x8475f22dd90afc1bc58d96c67ee326f330a2dc068e44e164480e1f27650d1d09472b06cf7b9e81f9ba311ae0d1b452a37ba7c984ca31b2b8c9ac05c1e24030f9184cf353bc489f294f910bca53641d323cb9465c294b94a4c9f1e1327c8528f29458066ca50e37871b298cfcc64ce306722e0b7b82941949fc47fe1f1f099f68,0x54e23d22e1916fc21618452a30294f949ec21fa79986cbef5193b8c9cca4de525b003fe108332e1304816f50f9787caca496521b0dfc5ef18ceb452c7296199a62181149ca57e3de28c400ad94aed18ef2a56e8c43352b302a55ef4f7af73f4b334efe802b61f70d7b30d3bfaa5561f74e33ad8c1f73d1329c0987e052a725e5,0xf208791fb191ce98d99c193fbde304b87c2518e0287120987ccd182ccb725685838253c0dae8fc0aa5ce152e302cd343266a96f94b6c7bd4b5ca5a656ee0da652cf086fe927cf9265988fd172c886e42cb208591faf91ce78d98c193dbde304b86cee518603fb23f53214622e170a3059c688dffdd4b2c09f2e198a657932aca,0x814c9ca64612da65f9980ef9dcf788baeb6bdcfdaccd5e6cde0056c801830c6332e3314678025b1eeeea49613e9c265d94c7c8ba6443f21699044c1fb3839d71bc78d9ac680632837b9837917118a77c51960287298d8904ca62e8fd4c4c298794c2ca60e5303297f94beca5ee52f329779486c27d184cb729759173c887642c,0xca1c2e00c1bdddc0c1cc330b8dc14f183ca34c00cd99fde319b2edc8da0604a9801db036d8015b1e8801c70bba9a58668b8bcbde145f929a383c066c0a9a187706d32366f3b80ad8060c00ff9299f84a676533727d592661853332532f22ed9110c85ae411723f6f239db120b81f377bc62661b9235dc2c2de802b63dcd7a995,0x6ee367706516f719971d8a79c51ae0066c64cd53730a6de1241f03e7ef78c1655b9037216816260053cae0dbe526f09f5e1332c8bbe4447216d9046c8fddc8e77c483607cec318cd966e44d01db058794dac6ce6340700e3801837ba9b3854d8ca6be535b29ab8066ca6a601db29a79496c90998e109fb999866f2636731a038,0x1112ca75e42e329d594deca53e14e9ca7464fb724cd329cf8539b29cb8066ca72637971b3d8d02c651e460ee45c7e538f29c58908c0fa1bde31328d095700a781b8c08a4e53877a85be411f08a93d907eb6054e0c9f664999e537f08bce45e3222590b8c85be41230a6f63dfee7ef67599cf387728bf02a]) (by decide+kernel)
def stopd8_23:=stops 36 [0xb88347085a0d0cfe00182792a0b9a05da27ba058a0baa19ba1cea27aa177a06ca044a06d844fc3c434c105cc220ba80d91fc217e1e3e468e078888a1d483b33f8408c822e5fbdb80a8bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 912 5356 [0xbcf8da0c682632970851be044b0bb92485607d3c21e9e1d095f2b06eb4ea88434701a6f36367f1a078ca4c8c1ec8b90c484e07d2c31822afe095b08373a50b9c8bd7de5314c9020f7bf9d029ba69bab50b9c11a89fbf8662bdd3883f7946d95e04b60160fa3bde31982af60f4b0041e0003dbf34f4f74c96600ef87790083def,0xaf27a3eae05cec0ac98563c98ac3934011d1ecfaad637ad3d3bdb087781fc1a8543a9a37cd3d112e02b0e4dfb501bc8393b23d329f025c8e1bfaf798fa156fda6fad42ef04aa6aa6f4636871a0b8ca6c2147180d1c890bc0fa99955fd507a9874258cac1bbc7af4b4fd6c7bc0b8bc3b8aaf8f5c1691ee03651efdf5a85d640c9,0xc126bc93878938c48661f5b00ad193159f274ea55a8172d3cdae2363c4b96fbfa2651c4082211e9ef18e1b47d1b1952a5cb444dbadc46a191847a7f2e0f0db56a5d34f26a28d685ae2b46e1c37f4e0acf88f82fa7bc7847100c00d17a820a57a88502b41146f02b4e19a83f8f1fc58ef7c8fe0d2982654e0be2c25ca62e4f049,0xcbd2655e2e6b0ee8335296b6cd765a3ebe1bf9ee478adbb7565066a52d6d9aecb490ec378e925bf12dd93263c01ff4887f4614e06204569ca48f04c244b0a8cb59f5bfa04a0e69e85eab055080fe6a92d821b04b63c8a1aa03457b992df5496968b7386f26d42fb07f3e3f9b1df3907f2e977ca699b458caac17c99172f8b96,0x1a6158f4d1a438d869a47992d329ac2a86b45bc0dea5bd5b4f648f3de86b5346b82d781a860e3bf37c0d9d35ba73648f431a99b5c06bbedf73d3fab11fd3b7c5650c68b77da86063bef1efc49b89b53263c01ff2637f421a2eedb4cacc5cde3d3dc8f2e67002b6425b6ddc69b4987739071c8193263d076db769a7a00ff88f90,0x423dad480d6f57b9c9b99fbcf500adbdc1dd9973f8077c7bc7e8fb54668f735ef6a52d9f5456af79ee1a861e0fedc7f663bf707f5694d34cda6c65760be6c173d8b9dc99733a4910c3ece015bb262b6e93ed7e57f55391ea57292a93aa0630de69bed8f007fd27af0b5e069d5b50c2c481fd783697195b892e730487e1f63121,0xd28eb028b8f50fb78572c2110ae183d7c3a12de560de661540a7c9beeef428fefc128051e82333dd39cd20eb5c4a39c02739023ed6b703d5c1c9161eb60b1b2fafb89e8f8b538b9828f418c10056d20848a100822b8e025ad22d74b6a287bda778d41fe1998c70003c227a031e1f71f7c018f0c8cc570cac0f57271a04d7437f,0x17d63106e83c068ba7f8e3fbf1ce1bd3bd32bf17438d79aecd]) (by decide+kernel)
def stop_d_8:=((((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))++((stopd8_6++(stopd8_7++stopd8_8))++(stopd8_9++(stopd8_10++stopd8_11))))++(((stopd8_12++(stopd8_13++stopd8_14))++(stopd8_15++(stopd8_16++stopd8_17)))++((stopd8_18++(stopd8_19++stopd8_20))++(stopd8_21++(stopd8_22++stopd8_23)))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5))) (LA (LA stopl8_6 (LA stopl8_7 stopl8_8)) (LA stopl8_9 (LA stopl8_10 stopl8_11)))) (LA (LA (LA stopl8_12 (LA stopl8_13 stopl8_14)) (LA stopl8_15 (LA stopl8_16 stopl8_17))) (LA (LA stopl8_18 (LA stopl8_19 stopl8_20)) (LA stopl8_21 (LA stopl8_22 stopl8_23)))))
def stop_x_8:=toC256 stop_d_8
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 366 0x1ffffffffff 0x20000000000 (ofL [0x20000000001,0x400000,0x100000000008,0x2000000,0x800000000040,0x10000000,0x4000000000200,0x80000000,0x20000000001000,0x400000000,0x100000000008000,0x2000000000,0x800000000040000,0x10000000000,0x200000,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffff]) stop_PM stop_QM stop_C16 stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nx:=stop_x_8) hs stop_cfg stop_l_8 rfl h
def stopd9_0:=stops 40 [0x1830682405004b804032c5a0800a082c02443a1080c02a60f0f803440c88c40e09413009b1e00fe8243f07c1c00dd020061900e040440b8367f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1805 369 [0x94d34d34d34d34d3528f365306464e8686ed43494d3f794d34d3255d65377ca72fa2b26f29a69a69a69a69a69a62593491ded6abc34133de534d324dc4c925e0d477ca6989a69a695f29cba609596fba6986e230d25c555aef4d34d34d34d5e5236534cf74d30dc77880b65d34d34d35e1a9a6b4b5cd6530ff69ee986e98ef97,0xd0ad520b46530dc77a64b91e37de534d34d34d34d4a69a88d93d94d4af0d993529db1035492989a7ee08981bcf5a8493ed137789cb9c6df5cd6106a69a69a69a69a69a69a69adcd94d3529f34bd5ee6929a7ef2a533799154f8565377ca69a72e56353759a9a64898a698a7ed19c922327db41211ae4347de531de992e386d37,0xf2bea2744b447d5a15df5289a1b9d0d45da9bb54c6ac6d134e8e6ccbac4dd794d3e794d32443ee9a61bbbe5d34d34d34d34d32494e2d78b5b22beea50b4c169e0d441a92b53c68a323c69ef24924a9423753af13b64974e5a492492934d34d34d1eecab29b536954f1544c0de4a5681a8d91de43ad25c6a1a7ba6a494c91319c,0xf33aa3be7e544ede6a6112d271a5d34ed6a2ad4d1ab135826b30d6bda9cbb62dd74c4c13253252be43722b69ef29f9477949365d34c4c4d9a69a18e2423716bd3eddd51993ed0d26a51dab3b65fdca55a98ef94c973709196727ba69357cf4d1de06f2f29a69a69a69a69a69a908e49220dcd565ca51a948a6e6cfba69a6a5dd,0x1564371de5f6d9794d34d34d34fd94d3c2da48490aa4fac6106d116cd586b444cb69bcd3d4bdaabb5766b48d711a1843454a4c578b53f752e981bc902d1df258344f026cb6aeba72ef3b7d4cb91a819135d524530dd319f6442cb6ccbbbc9f5354934d57354996cba69a69a69a69a69a69a611ca29231c14a455d367dd4ba606,0x94778dacd3b566dab2ebb2a42b734692e99b881374b68a2ed19a8ed5e5a49bbdcd1df13375e6c7ad4c4c14c911ee9a687d5f150dc4c3699334149e356e686e9b56bc8d925ddf9a353448ca90dd3107dd34f1a688ef4d3592b57d65e5492992cd0cb94735d5f2986e3be4c6da291b555682ce35124bfba69a69a69a6af2f53de5,0x633786c82312d6edaf4346046c62d4cec9a4bbbd34d34d34c4d34e312cadb2eb4ab92be2a4d34b26998d13fda264de5da9476ab6d5d9ad43417c5b0f361f6920b54aedea5b3736534fde534d34dde6e9f0ed9794a9b29f2ad879b248cb313077982a134d5e5b55e68c835780d9f74d31de68ad0925cdd34c64f74d340ca69a66,0xb2269a4d4a6ef11f4d495aa3b4003c7af8361d6c72d003b4fbca69926e74ed0925dde4a6993ee9a62684d325d543794c6534c0a4ea254fca9eb56aefc3dbcabe6b2f2af3449910d1355a7835006a1ad489a2aadec1a96b6afed2506899eb92d7d9b09363f68ef9e5be136906ca698a69a71aa7bca61b84634c669e2d144daa33,0x87db26b6686d2cdaf1b24b39052986eef476352468cd71689ed3414f5361a68331b5492fee9a69a69a69a66aaf2af6b92bfaa48b49269c534af696cd321a6e34ff6a28d4c1a9fb54d6ac2d1946b2ad012b0d5b5bf6bb4d829b1bb6536d00da05a54cd55db7bfda4d94d3f7977ca66f3a2b24eac6acaa9fecd979645b29f7fa0d,0x3fc39a992323bd37af1a84db4445aa4b41966c1ed8fda33a21a32986f0590925fdc92449a7ef9ea5e352bd076a7ed5ada98c6b80d4efc0ad8d5b31b49f9b5634003b4a69926e7e2d0925dde29a6acca8992a51243b43713254a6987bbbcbd58d69569d7dd495694ed2a1a08847e0d3c9a9535566aeed6ada718d0a99a4bcbded,0x5b59cbc891b7d5ada2ef35ed6f1ad819a33251e92fb4ded86dfedc55a0316cb1a9a69a70592c929a7ee9a642a6eac6ad6b1eb8aa40b4966954d2ada6bb51d0d2f1a9a6ef901a71e6d3e9a86351c6a84d551aba358168b40d685b29cbcb62d9709ae8b4079cf535fe6c28d855b223645693a34de8d6d1cd4ea86cd74db85b7bb4,0x9f3404bdaab7de4a5477ca64cbc8025e37132534c5d55f57f5935bf5c95eb546234d96a45da0456499a97353f68b0ed6a1a2ea35fa6c12d02ef444d8dda49ad19edb3e341b19b7ab71c6e64d00ef692d9253134fdc37252d535644cdc689a6ef130979751a2601deb2dbea64fba13190956ca2fac5ab391de5aafa54b440a7c8,0xd4a5c9991a524d37946e5ea3eaca7cea112d299a6134d869d8d3b5a8e35258d91de98a835626b0ad661add35c868bc8d795b24b90536196fc2d8c9a8975b45b445acd917bac11b95b7416809db586a699852ad75d5102d279a5eb4d069cad404e64c9a2a5b55d6b06d64daf0346066c2adf79b1734672cb4a1db6935602dca1b,0x24a9a25487bca1de46b4c66a05003ae5a5a33e]) (by decide+kernel)
def stopd9_1:=stops 8 [0x1b67f77e100789fddf801b0747f]
set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 457 494 [0x30457c21c6107b080d83f3c20e2f06f78356c1a2e0be3085a182c1c833504ff809472335815ad55d9bb6a09e584f1c6e3bc4f0c277e25c4eec2ecdf7013b7089d9920509958128f0913846bc22b6107701f96037ac1a2600bdf05518291c13f609430040991b89d781313027566624fe5ee07cd84e9c3bc51885e5a27468c979,0x94f0a058501c28063dc21ac10362f57d5a958ff5d44ffc27f613f709f984ecc272604cbc2252613ef06e240611bf08b18439c20fe101f09f587789f384f8c83f4ccc3b2ccc343a6c1c660df306af8346c27be13db0bcb4974190e6617ce0b47058597768553a30280c8252c27ae13d30d3b45ee08205c62afeb56b1feca89e7a,0xc14470a2185ee26b642536143f0084d877822d610fdb078d842045e5a20d23062982fbc0132625c50ec7a12a6086f040f850dc27fe13fb09ab84ccc256e12970a19850bc22ce10eb08418408c285614270a118507c1fae0f47078b83b3c1c6e0df706b18347c283614170a098503c8322c189e0c1305f582d2c161e5dda140e0,0x28de146b0289e04ffc27f613cf0276e13970270e1135f099b84aec253e122b09038470c2326116f084383f7c1e3e16f6874f839ac1bf60d27062b82fcc015561b4685258282c12ae087304118519c289e5ee28c6145f01b8a2d849fc0226614570ef1796c64b8b7b4514c368d08d30a1b8513c27e60144f213f720512c26260d,0x562b5795a5562dba6a294614670a598371de295e14ab12e294e18b6fb826c6133b095f84a8c22e610ef08458409c1fc60f4b079183b4c1c760dff06b3834ac191e0c5b060b82fdc169e0b13246d0a0f04ad821dc104e2d57b5a753554528c27fe13fb0a4f8526c292e14930a478522c290e14830a3f851ec28ee5bda28e66d1a,0xa3590812a72045dc840ac1fce03b5c2071fbd0d2f0649842fec16a60b171ded111e84af86610]) (by decide+kernel)
def stop_d_9:=(stopd9_0++stopd9_1)
theorem stop_l_9:stopL9 stop_d_9:=(LA stopl9_0 stopl9_1)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 28 369 [0x269a69a69a69a69a69a688b534d34d34cf66ca69a69a54d9]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 18374724043691139626
def wit : Circuit := ⟨[⟨.or,[2,5]⟩,⟨.or,[2,3]⟩,⟨.and,[4,6]⟩,⟨.not,[8]⟩,⟨.and,[0,9]⟩,⟨.and,[7,1]⟩,⟨.and,[9,1]⟩,⟨.not,[11]⟩,⟨.and,[10,13]⟩,⟨.or,[12,5]⟩,⟨.and,[15,3]⟩,⟨.and,[4,16]⟩,⟨.or,[17,14]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 11) (p2 := 27) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128094__k13

theorem PEqualNP.Outside.V_meta_128094__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128094__k13.upper, PEqualNP.Outside.V_meta_128094__k13.lower⟩
