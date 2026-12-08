import json,os,urllib.request
M=10**5;AD=range(4);Q=range(32)
L=[i%4*2+(i//4&1)for i in Q];N=[chr(97+L[i])+str(i//4+1)for i in Q]
def X(r,f):return r*4+f//2 if-1<r<8 and-1<f<8 else-1
ST=[tuple(X(i//4+dr,L[i]+df)for dr,df in((-1,-1),(-1,1),(1,-1),(1,1)))for i in Q]
JU=[tuple((t,u)if(t:=ST[i][k])>=0 and(u:=ST[t][k])>=0 else 0 for k in AD)for i in Q]
A=(4,2,4,7,11,17,26,0);C=(-2,0,3,5,5,3,0,-2)
PK=[10-(abs(2*L[i]-7)+abs(i//4*2-7))//2 for i in Q]
P=int.bit_count
def B(x):
 while x:b=x&-x;yield b.bit_length()-1;x^=b
def PS(p):
 q=p.split();v=[0]*4
 for i,ch in enumerate(q[0]):
  if ch!=".":v["bBwW".index(ch)]|=1<<i
 return(*v,),q[1]=="w",int(q[2])
def G(st,sd):
 a=sd*2;men,kings=st[a],st[a+1];fw=((2,3),(0,1))[sd];far=7-7*sd;en=st[2-a]|st[3-a];oc=men|kings|en;mv=[]
 for s in B(men|kings):
  kg=kings>>s&1;ds=AD if kg else fw;stack=[(s,oc^(1<<s),en,0,N[s])]
  while stack:
   sq,on,enn,cap,path=stack.pop();ex=0
   for d in ds:
    j=JU[sq][d]
    if j and(enn>>j[0])&1 and not(on>>j[1])&1:
     ex=1;b=1<<j[0];nc=cap|b
     if not kg and j[1]>>2==far:mv.append((s,j[1],nc,1,path+N[j[1]]))
     else:stack.append((j[1],on^b,enn^b,nc,path+N[j[1]]))
   if not ex and path[2:]:mv.append((s,sq,cap,0,path))
 if mv:return mv
 for pcs,ds,ism in((men,fw,1),(kings,AD,0)):
  for s in B(pcs):
   for d in ds:
    t=ST[s][d]
    if t>=0 and not(oc>>t)&1:mv.append((s,t,0,ism*(t>>2==far),N[s]+N[t]))
 return mv
def AP(st,sd,m):
 s,e,cap,cr,_=m;v=list(st);a=sd*2;b=a+(cr or v[a+1]>>s&1)
 v[a+1]&=~(1<<s);v[a]&=~(1<<s);v[b]|=1<<e;v[2-a]&=~cap;v[3-a]&=~cap;return(*v,)
def EV(st,sd):
 bm,bk,wm,wk=st;mt=100*(P(bm)-P(wm))+300*(P(bk)-P(wk));oc=sum(st)
 s=mt*(56-P(oc))//32+sum(A[i>>2]+C[L[i]]for i in B(bm))-sum(A[7-i//4]+C[L[i]]for i in B(wm))+sum(PK[i]for i in B(bk))-sum(PK[i]for i in B(wk))
 s+=3*sum(sg for pcs,ds,sg in((bm,(2,3),1),(bk,AD,1),(wm,(0,1),-1),(wk,AD,-1))for i in B(pcs)for d in ds if(t:=ST[i][d])>=0 and not(oc>>t)&1)
 return s*(1-2*sd)
AB=Exception
TT={};ND=BD=0;KL=[]
def S(st,sd,dp,al,be,ply,ck,pl):
 global ND;ND+=1
 if ND>BD:raise AB
 if ck>39:return 0
 mv=G(st,sd)
 if not mv:return-M+ply
 if pl>399:return 0
 if dp<1 and not mv[0][2]:return EV(st,sd)
 ent=TT.get(key:=(st,sd,ck));tm=ent and ent[3]
 if ent and ent[0]>=dp and(not ent[1]or(ent[1]==1 and ent[2]>=be)or(ent[1]==2 and ent[2]<=al)):return ent[2]
 ek=st[3-sd*2];k1=KL[ply]
 mv.sort(key=lambda m:-1e7*(m==tm)-(100*P(m[2])+200*P(m[2]&ek)if m[2]else 9e4 if m==k1 else 5e3*m[3]))
 best=-M*9;a0=al
 for ix,m in enumerate(mv):
  ns=AP(st,sd,m);nc=(ck+1)*(m[2]==0);R=lambda d,a,b:-S(ns,1-sd,d+(dp>0 and m[2]>0),a,b,ply+1,nc,pl+1)
  if ix==0:sc=R(dp-1,-be,-al)
  else:
   rd=dp>2 and ix>1 and m[2]==m[3]==0 and m!=k1
   sc=R(dp-1-rd,-al-1,-al)
   if rd and sc>al:sc=R(dp-1,-al-1,-al)
   if al<sc<be:sc=R(dp-1,-be,-al)
  if sc>best:best,bmv=sc,m
  if sc>al:al=sc
  if al>=be:
   if not m[2]:KL[ply]=m
   break
 TT[key]=(dp,(best>=be)or(best<=a0)*2,best,bmv)
 return best
def CH(st,sd,ck,pl,legal):
 global ND,BD,KL
 if len(legal)==1:return legal[0],0
 tt=P(sum(st));BD=(250,176,119,80)[(tt>7)+(tt>12)+(tt>18)]*100
 if len(legal)<4:BD=BD*7//5
 if pl>69:BD=BD*3//5
 if pl>139:BD=BD*2//3
 if len(TT)>3e5:TT.clear()
 ND=0;KL=[0]*256;key=(st,sd,ck);sc=0;dp=1
 while dp<65:
  try:sc=S(st,sd,dp,-M*9,M*9,0,ck,pl)
  except AB:break
  dp+=1
  if sc>M-1000:break
 ent=TT.get(key);mv=ent[3][4]if ent else legal[0]
 return(mv,sc)if mv in legal else(legal[0],sc)
def post(p,b):
 for _ in(1,2):
  try:
   with urllib.request.urlopen(urllib.request.Request(os.environ["MAKEFUN_ENV_URL"]+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"}))as x:return json.load(x)
  except Exception:pass
 exit(1)
if __name__=="__main__":
 while 1:
  g=post("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   st,sd,ck=PS(g["position"]);mv,sc=CH(st,sd,ck,g["plies"],g["legal_moves"])
   if sc<-2000:g=post("/resign",{"game":g["game"]});break
   g=post("/move",{"game":g["game"],"move":mv})
