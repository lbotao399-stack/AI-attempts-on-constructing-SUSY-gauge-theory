// Directed Wilson-only chain moments at N=36, original beta=4 log 36.
const S=10n**120n, iv=(a,b=a)=>[a,b], con=a=>iv(BigInt(a)*S);
const fd=(a,b)=>{if(b<=0n)throw Error("denominator");let q=a/b;if(a%b<0n)q--;return q;};
const cd=(a,b)=>-fd(-a,b), add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]);
const mul=(a,b)=>{if(a[0]<0n||b[0]<0n)throw Error("unexpected signed interval");return iv(fd(a[0]*b[0],S),cd(a[1]*b[1],S));};
const dv=(a,b)=>{b=BigInt(b);return iv(fd(a[0],b),cd(a[1],b));};
const ratio=(a,b)=>{if(a[0]<0n||b[0]<=0n)throw Error("nonpositive mass");return iv(fd(a[0]*S,b[1]),cd(a[1]*S,b[0]));};
const sc=(a,k)=>{k=BigInt(k);return iv(a[0]*k,a[1]*k);};
const pow=(a,n)=>{let z=con(1);for(;n;n>>=1,a=mul(a,a))if(n&1)z=mul(z,a);return z;};
const z=con(0), one=con(1), sum=a=>a.reduce(add,z);
function logRatio(n){const x=dv(one,n),xx=mul(x,x);let p=x,v=z;
  for(let k=0;k<136;k++){v=add(v,dv(p,2*k+1));p=mul(p,xx);}
  if(sc(dv(p,273),4)[1]>4n)throw Error("log analytic tail exceeds directed ticket");
  return add(sc(v,2),iv(0n,4n));
}
const beta=sc(add(logRatio(5),sc(logRatio(3),2)),8);
if(beta[0]<14n*S||beta[1]>15n*S)throw Error("wrong beta");
const bb=mul(beta,beta), c=sc(bb,26),d=sc(bb,10), H=sc(beta,4);
const RAD=225,CEN=320;
function analyticLeaf(k){
 let init=dv(one,4**k*([1,2,6][k])), prev=[init], cq=con(0), hi=init;
 let ret=Array.from({length:RAD+1},()=>z);
 for(let n=0;n<=RAD;n++){
   for(let j=0;j<=n;j++)ret[j]=add(ret[j],prev[j]);
   const denom=4*(n+1)*(n+k+2);
   if(n<RAD)prev=Array.from({length:n+2},(_,j)=>dv(add(j<=n?mul(c,prev[j]):z,j>0?mul(d,prev[j-1]):z),denom));
   init=dv(mul(init,add(c,d)),denom);if(n<RAD)hi=add(hi,init);
 }
 if(2n*(c[1]+d[1])>=BigInt(4*(RAD+2)*(RAD+k+3))*S)throw Error("leaf tail ratio");
 const tail=iv(0n,2n*init[1]);
 return {ret,sup:add(hi,tail),tail};
}
const leaves=[0,1,2].map(analyticLeaf);
const es=[one];for(let i=1;i<=CEN+1;i++)es.push(dv(mul(es[i-1],H),i));
if(2n*H[1]>BigInt(CEN+2)*S)throw Error("central exp ratio");
const te=iv(0n,2n*es[CEN+1][1]),se=add(sum(es.slice(0,CEN+1)),te);
const K=(2*RAD+CEN)>>1;
const b0=[one],b1=[dv(con(3),4)];
for(let k=1;k<=K;k++){b0.push(dv(sc(b0[k-1],2*k-1),2*(k+1)));b1.push(dv(sc(b1[k-1],2*k-1),2*(k+2)));}
const moments=[b0,b1].map(b=>Array.from({length:2*RAD+1},(_,p)=>{
 let M=z;for(let n=p%2;n<=CEN;n+=2)M=add(M,mul(es[n],b[(n+p)>>1]));return add(M,te);
}));
function int(a,b,q){
 const A=leaves[a], B=leaves[b];
 let m=z;for(let i=0;i<=RAD;i++)for(let j=0;j<=RAD;j++)m=add(m,mul(mul(A.ret[i],B.ret[j]),moments[q][i+j]));
 const err=mul(se,add(mul(A.tail,B.sup),mul(B.tail,A.sup)));
 return add(m,iv(0n,err[1]));
}
const Z=int(0,0,0), y2=ratio(dv(int(0,0,1),3),Z);
const xy=ratio(dv(sc(mul(beta,int(1,0,1)),2),3),Z);
const xz=ratio(dv(sc(mul(bb,int(1,1,1)),4),3),Z);
const x2=ratio(add(sc(int(1,0,0),2),dv(sc(mul(bb,int(2,0,1)),4),3)),Z);
const corrEnd=ratio(xz,x2), scaledZ=dv(Z,36n**64n);
function checkBins(a,l,u,k){const v=10n**BigInt(k);if(a[0]*v<=BigInt(l)*S||a[1]*v>=BigInt(u)*S)throw Error("unexpected physical outward interval");}
const display=a=>a.map(t=>Number(t)/1e120);
const data={scaledZ:display(scaledZ),centerVar:display(y2),endVar:display(x2),adjacentCovariance:display(xy),endToEndCovariance:display(xz),endToEndCorrelation:display(corrEnd)};
checkBins(scaledZ,1083466872n,1083466873n,18);
checkBins(y2,12131019892n,12131019893n,12);
checkBins(x2,11778375969n,11778375970n,12);
checkBins(xy,1995044296n,1995044297n,12);
checkBins(xz,328103509n,328103510n,12);
checkBins(corrEnd,27856430301n,27856430302n,12);
console.log({outwardPhysicalBins:6,radialTaylor:RAD,centerTaylor:CEN,...data});
