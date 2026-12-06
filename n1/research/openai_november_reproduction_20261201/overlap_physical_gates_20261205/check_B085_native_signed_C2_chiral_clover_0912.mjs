// Real-part arithmetic in two embeddings i -> ±i of F_1009; actual AP shifts.
const p=1009, mod=x=>((x%p)+p)%p, I=Array.from({length:p},(_,x)=>x).find(x=>mod(x*x)===p-1), h=505;
const d=4, ticks=[0,1,2,3], sig=[-1,1];let checks=0;
const chk=(a,b)=>{if(mod(a-b))throw Error("native clover identity");checks++;};
const pauli=(kind,i)=>kind===0?[[0,1],[1,0]]:kind===1?[[0,-i],[i,0]]:[[1,0],[0,-1]];
const one=[[1,0],[0,1]], kron=(a,b)=>ticks.map(i=>ticks.map(j=>mod(a[i>>1][j>>1]*b[i&1][j&1])));
const G=ii=>[kron(pauli(0,ii),one),kron(pauli(1,ii),one),kron(pauli(2,ii),pauli(0,ii)),kron(pauli(2,ii),pauli(1,ii))];
const pm=[G(I),G(-I)];
const A=(x,y)=>x.map((u,i)=>mod(u+y[i])), S=(x,y)=>x.map((u,i)=>mod(u-y[i]));
const mul=(a,b)=>ticks.map(i=>ticks.map(j=>mod(ticks.reduce((s,k)=>s+a[i][k]*b[k][j],0))));
const gram=(X,Y)=>mod(h*mod(X[0].reduce((s,x,i)=>s+x*Y[1][i]+X[1][i]*Y[0][i],0)));
for(let q=0;q<2;q++){
 const g=pm[q], gam=mul(mul(mul(g[0],g[1]),g[2]),g[3]);
 for(const [i,j,k,l,sign] of [[0,1,2,3,-1],[0,2,1,3,1],[0,3,1,2,-1]]){
 const x=mul(mul(g[i],g[j]),gam),y=mul(g[k],g[l]);for(const a of ticks)for(const b of ticks)chk(x[a][b],sign*y[a][b]);
 }
}
for(const N of [2,3])for(let seed=1;seed<=6;seed++){
 const V=N**4, span=12*V,len=Array.from({length:span},(_,x)=>x), links=Array.from({length:V},(_,x)=>ticks.map(y=>{
  const f=(x*x+13*x*y+seed*(7*x+117*y)+61*y*y)%24,s=f%3,r=(f>>2)&1,v=(f>>3)&1;
  // cyclic permutation det +, multiplied by an even number of coordinate signs
  return [s,[r?-1:1,v?-1:1,r!==v?-1:1]];
 }));
 const shift=(dir,eps,Y)=>Y.map(y=>len.map(k=>{
  const x=Math.floor(k/12),sp=Math.floor(k%12/3),col=k%3,b=N**dir,a=Math.floor(x/b)%N,
        xp=x+(((a+eps+N)%N)-a)*b, ap=dir===0&&(eps===1?a===N-1:a===0)?-1:1;
  const [s,d]=links[eps===1?x:xp][dir];
  return mod(ap*(eps===1?d[col]*y[12*xp+3*sp+(col+s)%3]:
     d[(col-s+3)%3]*y[12*xp+3*sp+(col-s+3)%3]));
 }));
 const blend=(X,Y,op)=>[op(X[0],Y[0]),op(X[1],Y[1])];
 const spin=(i,j,Y)=>Y.map((y,q)=>{const g=mul(pm[q][i],pm[q][j]);return len.map(k=>{
  const x=Math.floor(k/12),sp=Math.floor(k%12/3),col=k%3;
  return mod(ticks.reduce((acc,s)=>acc+g[sp][s]*y[12*x+3*s+col],0));});});
 const Y=[len.map(k=>mod((k*k+seed*k+3*k*k*k)+I*(43*k+seed))),len.map(k=>mod((k*k+seed*k+3*k*k*k)-I*(43*k+seed)))];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
 let direct=0,clover=0,error=0,square=0;
 for(const ep of sig)for(const de of sig){
  const a=(Y)=>shift(i,ep,Y),b=(Y)=>shift(j,de,Y),ad=(Y)=>shift(i,-ep,Y),bd=(Y)=>shift(j,-de,Y),
  P=(Y)=>a(b(ad(bd(Y)))),Pd=(Y)=>b(a(bd(ad(Y)))),W=(Y)=>b(a(Y)),Po=(Y)=>ad(bd(a(b(Y))));
  const z=W(Y), unw=blend(Y,z,S), kd=(Y)=>blend(P(Y),Pd(Y),S).map(u=>u.map(x=>mod(h*x))),
   rr=(Y)=>blend(P(Y),Pd(Y),A).map((u,k)=>u.map((x,i)=>mod(h*x-Y[k][i])));
  const actual=blend(a(b(Y)),z,S), other=blend(P(z),z,S);
  for(const q of [0,1])for(const k of len)chk(actual[q][k],other[q][k]);
  const rev=ad(bd(P(z))),target=Po(Y);for(const q of [0,1])for(const k of len)chk(rev[q][k],target[q][k]);
  const lhs=gram(Y,spin(i,j,kd(z))), fir=gram(Y,spin(i,j,kd(Y))), sec=gram(z,spin(i,j,kd(z))),last=gram(unw,spin(i,j,kd(unw)));
  chk(2*lhs,fir+sec-last);
  direct-=ep*de*gram(Y,spin(i,j,actual));clover-=ep*de*fir;error+=ep*de*last;square-=ep*de*gram(Y,spin(i,j,rr(z)));
  const chord=blend(P(Y),Y,S), rword=blend(blend(P(Y),Pd(Y),A),Y.map(r=>r.map(x=>mod(2*x))),S);
  chk(gram(chord,chord),-gram(Y,rword));
 }
 chk(2*direct,2*clover+error+2*square);
 }
}
console.log(checks+" exact native AP transport, clover, chiral and square identities passed.");
