const N=36,S=10n**90n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],t=a[1]*b[1],m0=p<q?p:q,m1=r<t?r:t,M0=p>q?p:q,M1=r>t?r:t;return iv(fd(m0<m1?m0:m1,S),cd(M0>M1?M0:M1,S));};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<96;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}

function logatanh(x){
 let t=x,acc=cn(0),sq=mul(x,x);
 for(let k=0;k<94;k++){acc=add(acc,ldiv(t,2*k+1));t=mul(t,sq);}
 return add(sc(acc,2),iv(0n,4n));
}
const beta=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),8);
if(beta[0]<14n*S||beta[1]>15n*S)throw Error("beta calibration");
const h=sc(beta,5),one=cn(1),zero=()=>cn(0),pp=a=>a.reduce(add,cn(0));
function et(a,n){let q=[one];for(let j=1;j<=n;j++)q.push(ldiv(mul(q.at(-1),a),j));return q;}
const L=110,J=320,he=et(h,J+1),be=et(beta,L+1),
 te=iv(0n,2n*he[J+1][1]),tb=iv(0n,2n*be[L+1][1]),td=iv(0n,2n*be[L][1]);
const eh=div(one,add(pp(he.slice(0,J+1)),te)),eb=div(one,add(pp(be.slice(0,L+1)),tb));
const ma=Array.from({length:(L+J+4)>>1},()=>Array.from({length:(L>>1)+2},zero));ma[0][0]=one;
for(let a=1;a<ma.length;a++)ma[a][0]=ldiv(sc(ma[a-1][0],2*a-1),2*(a+1));
for(let a=0;a<ma.length;a++)for(let k=1;k<ma[a].length;k++)ma[a][k]=ldiv(sc(ma[a][k-1],2*k+1),2*(a+k+1));
const T=Array.from({length:L+3},(_,i)=>Array.from({length:(L>>1)+1},(_,k)=>{
 let z=zero();for(let j=i%2;j<=J;j+=2)z=add(z,mul(he[j],ma[(i+j)>>1][k]));
 return mul(eh,add(z,te));
}));
let Z=zero(),q0=zero(),q02=zero(),clock=zero(),tangent=zero(),tangentVar=zero();
for(let n=0;n<=L;n++)for(let k=0;k<=n/2;k++){
 const i=n-2*k,base=T[i][k];let cnt=1n;for(let a=1;a<=2*k;a++)cnt=cnt*BigInt(i+a)/BigInt(a);
 const w=ldiv(sc(be[n],cnt),2*k+1);
 Z=add(Z,mul(w,mul(base,base)));
 q0=add(q0,mul(w,mul(base,T[i+1][k])));
 q02=add(q02,mul(w,mul(base,T[i+2][k])));
 tangentVar=add(tangentVar,ldiv(mul(w,mul(base,sub(base,T[i+2][k]))),3));
 if(n>0){
  const wd=ldiv(sc(be[n-1],cnt),n*(2*k+1));
  clock=add(clock,sc(mul(wd,mul(base,base)),i));tangent=add(tangent,ldiv(sc(mul(wd,mul(base,base)),2*k),3));
 }
}
const addtail=(z,t)=>add(z,iv(-t[1],t[1]));
const zz=mul(eb,addtail(Z,tb)),den=addtail(Z,tb),mean=div(addtail(q0,tb),den),mea2=div(addtail(q02,tb),den);
const cross=div(addtail(clock,td),den),trans=div(addtail(tangent,td),den),transvar=div(addtail(tangentVar,tb),den);
const ratio=div(trans,transvar),clockCov=sub(cross,mul(mean,mean));
const indep=div(T[1][0],T[0][0]);
const bracket=(x,lo0,hi0,scale)=>{const a=lo(BigInt(lo0),10n**BigInt(scale)),b=lo(BigInt(hi0),10n**BigInt(scale));if(x[0]<=a[1]||x[1]>=b[0])throw Error("fixture bound "+x.map(v=>Number(v)/Number(S)));};
const dis=x=>x.map(v=>Number(v)/Number(S));
if(trans[0]<=0n||clockCov[0]<=0n||sub(mean,indep)[0]<=0n)throw Error("physical sign");
console.log({beta:dis(beta),Z:dis(zz),q0:dis(mean),q02:dis(mea2),trans:dis(trans),transvar:dis(transvar),ratio:dis(ratio),clockCov:dis(clockCov),independentMean:dis(indep),tail:dis(mul(eb,tb)),derivTail:dis(mul(eb,td))});
