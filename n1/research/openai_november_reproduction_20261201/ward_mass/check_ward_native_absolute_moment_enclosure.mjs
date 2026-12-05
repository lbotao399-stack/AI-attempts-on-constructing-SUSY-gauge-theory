// Algebraic replay for absolute mark / covariances, not a physical cofactor calculation.
const abs=x=>x<0n?-x:x;
const gcd=(x,y)=>{x=abs(x);while(y)[x,y]=[y,x%y];return x};
function Q(x,y=1n){x=BigInt(x);y=BigInt(y);if(y===0n)throw Error("zero denominator");if(y<0n){x=-x;y=-y}const d=gcd(x,y);return[x/d,y/d]}
const plus=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]);
const neg=x=>[-x[0],x[1]],sub=(x,y)=>plus(x,neg(y));
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
const z=Q(0),one=Q(1),sq=x=>mul(x,x),cmp=(x,y)=>x[0]*y[1]-x[1]*y[0],sum=l=>l.reduce(plus,z);
const power=(x,m)=>{let y=one;while(m--)y=mul(y,x);return y};
const aq=x=>[abs(x[0]),x[1]];
const upper=(x,H,M)=>{if(!H[0])return[z,z];const r=sub(one,sq(div(x,H)));let tau=one,p=one,pr=one;for(let n=1;n<=M;n++){const c=div(tau,Q(2*n));tau=sub(tau,c);pr=mul(pr,r);p=sub(p,mul(c,pr));}return [mul(H,sub(p,mul(tau,mul(pr,r)))),mul(H,p)]};
const scMat=(x,t)=>x.map(r=>r.map(v=>mul(v,t))), addMat=(x,y)=>x.map((r,i)=>r.map((v,j)=>plus(v,y[i][j])));
const diffMat=(x,y)=>addMat(x,scMat(y,Q(-1))),outer=x=>x.map(a=>x.map(b=>mul(a,b)));
const Z=()=>[[z,z],[z,z]],ID=[[one,z],[z,one]];
const tr=x=>plus(x[0][0],x[1][1]); let count=0;
const ck=(q,msg)=>{if(!q)throw Error(msg);count++};
const psd=x=>x[0][0][0]>=0n&&x[1][1][0]>=0n&&cmp(mul(x[0][0],x[1][1]),sq(x[0][1]))>=0n&&cmp(x[0][1],x[1][0])===0n;
let seed=11;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%31};
for(let k=0;k<192;k++){
  const M=1+k%6,d=k%7,L=2+k%5,H=[Q(2),Q(3)],R=Q(5);
  const wl=Array.from({length:L},()=>Q(1+rnd())),W=div(one,sum(wl));
  let low=z,up=z,a=z,e=z,m=Z(),real=Z(),avg=[z,z];
  for(let i=0;i<L;i++){
    // Y already includes the unchanged positive absolute weights.
    const Y=k%17===0?[z,z]:i===0?[z,z]:[Q(rnd()-15,8),Q(rnd()-15,6)];
    const w=mul(wl[i],W), A=sum(Y.map(aq));
    const bd=Y.map((x,j)=>upper(x,H[j],M)),lm=sum(bd.map(x=>x[0])),um=sum(bd.map(x=>x[1]));
    ck(cmp(lm,z)>=0n&&cmp(lm,A)<=0n&&cmp(A,um)<=0n&&cmp(um,R)<=0n,"mark bracket");
    const v=sub(one,div(um,R)),inv=div(sum(Array.from({length:d+1},(_,j)=>power(v,j))),R);
    const F=outer(Y), M0=scMat(F,inv), A0=A[0]?scMat(F,div(one,A)):Z();
    const E=plus(sub(um,lm),mul(um,power(v,d+1))),ms=diffMat(A0,M0);
    ck(psd(ms)&&cmp(tr(ms),E)<=0n,"pointwise PSD trace enclosure");
    low=plus(low,mul(w,lm));up=plus(up,mul(w,um));a=plus(a,mul(w,A));e=plus(e,mul(w,E));
    m=addMat(m,scMat(M0,w));real=addMat(real,scMat(A0,w));avg=avg.map((x,j)=>plus(x,mul(w,Y[j])));
  }
  ck(psd(diffMat(real,m))&&cmp(tr(diffMat(real,m)),e)<=0n,"joint matrix enclosure");
  if(!low[0]){ck(!a[0],"all-zero control");continue}
  const ww=outer(avg),C=diffMat(scMat(real,div(one,a)),scMat(ww,div(one,sq(a))));
  const lo=diffMat(scMat(m,div(one,up)),scMat(ww,div(one,sq(low))));
  const hi=diffMat(scMat(addMat(m,scMat(ID,e)),div(one,low)),scMat(ww,div(one,sq(up))));
  ck(psd(diffMat(C,lo))&&psd(diffMat(hi,C)),"centered covariance enclosure");
  ck(cmp(sub(one,div(a,up)),div(sub(up,low),up))<=0n,"exterior total variation upper");
}
console.log(JSON.stringify({exactChecks:count,fixtures:192}));
