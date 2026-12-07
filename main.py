import json,os,sys,urllib.request
E=os.environ["MAKEFUN_ENV_URL"]
M=100000;AD=range(4);FW=((2,3),(0,1));D=((-1,-1),(-1,1),(1,-1),(1,1));Q=range(32)
L=[2*(i%4)+(i//4&1)for i in Q];N=["abcdefgh"[L[i]]+str(i//4+1)for i in Q]
def X(r,f):return r*4+(f-(r&1))//2 if 0<=r<8 and 0<=f<8 else -1
ST=[tuple(X(i//4+dr,L[i]+df)for dr,df in D)for i in Q]
JU=[tuple((ST[i][k],l)if(l:=X(i//4+2*D[k][0],L[i]+2*D[k][1]))>=0 else None for k in AD)for i in Q]
PK=[10-(abs(2*L[i]-7)+abs(2*(i//4)-7))//2 for i in Q];A=(4,2,4,7,11,17,26,0);C=(-2,0,3,5,5,3,0,-2)
P=int.bit_count
def B(x):
 while x:b=x&-x;yield b.bit_length()-1;x^=b
def PS(p):
 q=p.split();v=[0]*4
 for i,ch in enumerate(q[0]):
  if ch!=".":v["bBwW".index(ch)]|=1<<i
 return(*v,),q[1]=="w",int(q[2])
def G(st,sd):
 a=sd*2;men,kings=st[a],st[a+1];fw=FW[sd];far=7-7*sd;en=st[2-a]|st[3-a];oc=st[0]|st[1]|st[2]|st[3];mv=[]
 for s in B(men|kings):
  kg=(kings>>s)&1;ds=AD if kg else fw;stack=[(s,oc^(1<<s),en,0,(s,))]
  while stack:
   sq,on,enn,cap,path=stack.pop();ex=0
   for d in ds:
    j=JU[sq][d]
    if j and(enn>>j[0])&1 and not(on>>j[1])&1:
     ex=1;nc=cap|(1<<j[0])
     if not kg and j[1]//4==far:mv.append((s,j[1],nc,1,path+(j[1],)))
     else:stack.append((j[1],on^(1<<j[0]),enn^(1<<j[0]),nc,path+(j[1],)))
   if not ex and len(path)>1:mv.append((s,sq,cap,0,path))
 if mv:return mv
 for pcs,ds,ism in((men,fw,1),(kings,AD,0)):
  for s in B(pcs):
   for d in ds:
    t=ST[s][d]
    if t>=0 and not(oc>>t)&1:mv.append((s,t,0,ism and t//4==far,(s,t)))
 return mv
def AP(st,sd,m):
 s,e,cap,cr,_=m;v=list(st);a=sd*2;b=a+((v[a+1]>>s)&1 or bool(cr))
 v[a+1]&=~(1<<s);v[a]&=~(1<<s);v[b]|=1<<e;v[2-a]&=~cap;v[3-a]&=~cap;return(*v,)
def EV(st,sd):
 bm,bk,wm,wk=st;mt=100*(P(bm)-P(wm))+300*(P(bk)-P(wk));oc=bm|bk|wm|wk
 s=mt+mt*(24-P(oc))//32+sum(A[i//4]+C[L[i]]for i in B(bm))-sum(A[7-i//4]+C[L[i]]for i in B(wm))+sum(PK[i]for i in B(bk))-sum(PK[i]for i in B(wk))
 s+=3*sum(sg for pcs,ds,sg in((bm,FW[0],1),(bk,AD,1),(wm,FW[1],-1),(wk,AD,-1))for i in B(pcs)for d in ds if(t:=ST[i][d])>=0 and not(oc>>t)&1)
 return s*(1-2*sd)
AB=Exception
TT={};ND=BD=0;KL=[]
def S(st,sd,dp,al,be,ply,ck,pl):
 global ND;ND+=1
 if ND>BD:raise AB
 if ck>=40:return 0
 mv=G(st,sd)
 if not mv:return-M+ply
 if pl>=400:return 0
 if dp<=0 and not mv[0][2]:return EV(st,sd)
 key=(st,sd,ck);ent=TT.get(key);tm=ent and ent[3]
 if ent and ent[0]>=dp:
  fl,sc=ent[1],ent[2]
  if fl==0 or(fl==1 and sc>=be)or(fl==2 and sc<=al):return sc
 ek=st[3-sd*2];k1=KL[ply]
 mv.sort(key=lambda m:(m==tm,100*P(m[2])+200*P(m[2]&ek)if m[2]else 9e4 if m==k1 else 5e3 if m[3]else 0),reverse=True)
 best=-M*9;a0=al
 for ix,m in enumerate(mv):
  ns=AP(st,sd,m);nc=0 if m[2]else ck+1
  if ix==0:sc=-S(ns,1-sd,dp-1,-be,-al,ply+1,nc,pl+1)
  else:
   sc=-S(ns,1-sd,dp-1,-al-1,-al,ply+1,nc,pl+1)
   if al<sc<be:sc=-S(ns,1-sd,dp-1,-be,-al,ply+1,nc,pl+1)
  if sc>best:best,bmv=sc,m
  if sc>al:al=sc
  if al>=be:
   if not m[2]:KL[ply]=m
   break
 TT[key]=(dp,0 if a0<best<be else 1 if best>=be else 2,best,bmv)
 return best
def CH(st,sd,ck,pl,legal):
 global ND,BD,KL
 if len(legal)==1:return legal[0],0
 tt=P(st[0]|st[1]|st[2]|st[3]);BD=(22000,15500,10500,7000)[(tt>7)+(tt>12)+(tt>18)]
 if len(legal)<=3:BD=BD*7//5
 if pl>=70:BD=BD*3//5
 if pl>=140:BD=BD*2//3
 if len(TT)>300000:TT.clear()
 ND=0;KL=[None]*256;key=(st,sd,ck);sc=0;dp=1
 while dp<65:
  try:sc=S(st,sd,dp,-M*9,M*9,0,ck,pl)
  except AB:break
  dp+=1
  if sc>M-1000:break
 ent=TT.get(key);mv="".join(N[i]for i in ent[3][4])if ent else legal[0]
 return(mv,sc)if mv in legal else(legal[0],sc)
def post(p,b):
 for _ in(1,2,3):
  try:
   with urllib.request.urlopen(urllib.request.Request(E+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"}))as x:return json.load(x)
  except urllib.error.URLError:pass
 sys.exit(1)
if __name__=="__main__":
 while 1:
  g=post("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   st,sd,ck=PS(g["position"]);mv,sc=CH(st,sd,ck,g["plies"],g["legal_moves"])
   if sc<-2000:g=post("/resign",{"game":g["game"]});break
   g=post("/move",{"game":g["game"],"move":mv})
