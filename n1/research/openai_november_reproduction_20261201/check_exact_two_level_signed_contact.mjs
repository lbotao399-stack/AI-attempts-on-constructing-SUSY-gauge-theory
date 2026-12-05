// Exact rational first-order replay of the signed, nested native transfer algebra.
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n)return q(-a,-b);const g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,q(-b[0],b[1])),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const zero=q(0),one=q(1),sum=a=>a.reduce(add,zero),sq=a=>mul(a,a);
const j=(a,b=0)=>[q(a),q(b)],jsum=a=>a.reduce((s,v)=>[add(s[0],v[0]),add(s[1],v[1])],j(0)),jm=(a,b)=>[mul(a[0],b[0]),add(mul(a[0],b[1]),mul(a[1],b[0]))],jd=(a,b)=>[div(a[0],b[0]),div(sub(mul(a[1],b[0]),mul(a[0],b[1])),sq(b[0]))],jneg=a=>a.map(v=>sub(zero,v));
const jsub=(a,b)=>jsum([a,jneg(b)]);
let tests=0,cellZeros=0;
function eq(a,b,msg){tests++;if(a[0]!==b[0]||a[1]!==b[1])throw Error(msg+": "+a+" vs "+b);}
const ids=n=>Array.from({length:n},(_,i)=>i);
for(let seed=1;seed<=100;seed++){
 const w=ids(12).map(i=>j(1+(i*seed+17*i*i)%13,(seed*19+i*i)%17-8)),U=ids(12).map(i=>j((i+3*seed)%23-11,(i*i+seed)%13-6));
 const V=ids(12).map(i=>j((seed+2*i*i)%19-9,(seed+7*i)%17-8));
 const groups=ids(4).map(i=>[3*i,3*i+1,3*i+2]),supergroups=[[0,1],[2,3]];
 // Deliberate exact child vacuum mean zero, without making its derivative vanish.
 V[0]=[w[1][0],q(7)];V[1]=[sub(zero,w[0][0]),q(-2)];V[2]=j(0,1);
 const P=(x,ws,G)=>jd(jsum(G.map(i=>jm(x[i],ws[i]))),jsum(G.map(i=>ws[i])));
 const wH=groups.map(G=>jsum(G.map(i=>w[i]))),wK=supergroups.map(G=>jsum(G.map(i=>wH[i]))),EH=wH.map(z=>div(z[1],z[0])),EK=wK.map(z=>div(z[1],z[0]));
 const UH=groups.map(G=>P(U,w,G)),VH=groups.map(G=>P(V,w,G));if(VH[0][0][0]===0n)cellZeros++;
 const UK=supergroups.map(G=>P(UH,wH,G)),VK=supergroups.map(G=>P(VH,wH,G));
 for(const i of ids(2)){
  const G=supergroups[i],gg=G.flatMap(g=>groups[g]);
  for(const [F,FH,FK] of [[U,UH,UK],[V,VH,VK]]){
   const direct=P(F,w,gg);eq(direct[0],FK[i][0],"raw tower");eq(direct[1],FK[i][1],"marked tower");
   const transport=div(sum(G.map(g=>mul(wH[g][0],add(FH[g][1],mul(FH[g][0],sub(EH[g],EK[i])))))),wK[i][0]);eq(transport,FK[i][1],"adjacent covariance");
  }
  if(VK[i][0][0]){
   const R=jd(UK[i],VK[i]),between=G.map(g=>mul(sub(UH[g][0],mul(R[0],VH[g][0])),sub(EH[g],EK[i])));
   const within=G.map(g=>sub(UH[g][1],mul(R[0],VH[g][1])));
   eq(mul(VK[i][0],R[1]),div(sum(G.map((g,k)=>mul(wH[g][0],add(between[k],within[k])))),wK[i][0]),"signed quotient contact");
  }
 }
 const A=ids(12).map(i=>j(2+Math.abs(Number(U[i][0][0]))+Math.abs(Number(V[i][0][0])),i%3-1)),H=ids(12).map(i=>j(1+(seed+i*i)%11,(i+seed)%5-2));
 const Z=jsum(wH),EH0=div(Z[1],Z[0]),qq=ids(4).map(i=>j(3*i-2,seed-i));const q0=P(qq,wH,ids(4)),Qc=qq.map(t=>jsub(t,q0));
 for(const K of [A,H]){
  const KH=groups.map(G=>P(K,w,G)),KK=supergroups.map(G=>P(KH,wH,G)),k0=P(KH,wH,ids(4));
  const lift=ids(12).map(i=>{const g=Math.floor(i/3);return jm(jd(K[i],KH[g]),Qc[g]);});
  const integral=P(lift,w,ids(12));eq(integral[0],zero,"lift centered");eq(integral[1],zero,"differentiated lift centered");
  for(const g of ids(4)){
   const cell=P(lift,w,groups[g]);eq(cell[0],Qc[g][0],"projection");eq(cell[1],Qc[g][1],"differentiated projection");
   const native=groups[g].map(i=>mul(w[i][0],add(lift[i][1],mul(lift[i][0],sub(div(w[i][1],w[i][0]),EH0)))));
   eq(div(sum(native),wH[g][0]),add(Qc[g][1],mul(Qc[g][0],sub(EH[g],EH0))),"predicable lifted response");
   const i=3*g,k=Math.floor(g/2);
   const tel=jm(jm(jd(K[i],KH[g]),jd(KH[g],KK[k])),jd(KK[k],k0)),full=jd(K[i],k0);
   eq(tel[0],full[0],"pointwise lift cocycle");eq(tel[1],full[1],"contact derivative cocycle");
  }
  if(K===A){
   const nf=sum(ids(12).map(i=>mul(w[i][0],div(sq(lift[i][0]),A[i][0]))));
   const coarse=sum(ids(4).map(g=>mul(wH[g][0],div(sq(Qc[g][0]),KH[g][0]))));
   eq(nf,coarse,"exact A-relative squared norm");
  }
 }
}
if(cellZeros!==100)throw Error("missed signed-zero stress test");
console.log({tests,cellZeros});
