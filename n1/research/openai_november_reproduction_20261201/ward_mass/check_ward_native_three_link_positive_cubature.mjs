import assert from 'node:assert/strict';
const {checks,nonzeroVolume}=(()=>{
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function Q(a,b=1){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g];}
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),mul=([a,b],[c,d])=>Q(a*c,b*d);
const zero=Q(0), sum=(xs)=>xs.reduce(add,zero);
function C(n,k){if(k<0||k>n)return 0n;let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n+1-j)/BigInt(j);return v;}
function df(n){let r=1n;for(;n>=1;n-=2)r*=BigInt(n);return r;}
function momentS2(x,y,z){return ((x|y|z)&1)?zero:Q(df(x-1)*df(y-1)*df(z-1),df(x+y+z+1));}
function momentCircle(x,y){return ((x|y)&1)?zero:Q(df(x-1)*df(y-1),df(x+y));}
function scaled(a,i){return mul(a,Q(i));}
function ih(p,h){return p%2?zero:sum(Array.from({length:h+1},(_,j)=>Q((-1n)**BigInt(j)*C(h,j),p+2*j+1)));}
function relatives(a,b,c,d){
 let z=zero;
 for(let j=0;j<=c;j++){
  if((j|d)&1)continue;
  const h=(j+d)/2;
  z=add(z,scaled(mul(mul(ih(a+c-j,h),ih(b+c-j,h)),momentCircle(j,d)),C(c,j)));
 }return z;
}
function cart(a,b,c,d){
 let z=zero;
 for(let i=0;i<=c;i++)for(let j=0;j<=c-i;j++){
  const k=c-i-j, n=C(c,i)*C(c-i,j);
  for(let l=0;l<=d;l++){
   const h=d-l;
   const x=momentS2(i+l,j+h,k+a),y=momentS2(i+h,j+l,k+b);
   z=add(z,scaled(mul(x,y),n*C(d,l)*(-1n)**BigInt(h)));
  }
 }
 return z;
}
let checks=0, nonzeroVolume=0;
for(let a=0;a<=9;a++)for(let b=0;b<=8;b++)for(let c=0;c<=8;c++)for(let d=0;d<=8;d++){
 if(a+b+d>9||a+c+d>9||b+c+d>8)continue;
 const expected=cart(a,b,c,d), now=relatives(a,b,c,d);
 assert.deepStrictEqual(now,expected);checks++;
 if(d&&now[0])nonzeroVolume++;
}
assert(nonzeroVolume>0);checks++;
assert.deepStrictEqual(relatives(0,0,0,2),Q(2,9));checks++;
// Check the Gauss degree-five polynomial is orthogonal to every lower power
// under the same uniform measure. Nine equally spaced rotations kill all
// nonzero Fourier modes in the needed bandwidth; use residues modulo 9.
const p=[[5,63],[3,-70],[1,15]];
for(let k=0;k<=4;k++){assert.deepStrictEqual(sum(p.map(([j,v])=>(k+j)%2?zero:Q(v,k+j+1))),zero);checks++;}
for(let k=-8;k<=8;k++)if(k){
  const freq=Array(9).fill(0);for(let j=0;j<9;j++)freq[(k*j%9+9)%9]++;
  // Phi_9=x^6+x^3+1. Equal counts in each residue class modulo 3
  // say precisely that this sum of exponents is divisible by Phi_9.
  for(let j=0;j<3;j++){assert(freq[j]===freq[j+3]&&freq[j]===freq[j+6]);checks++;}
}


return {checks,nonzeroVolume};})();
const N=36,S=10n**72n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);

const one=cn(1);
const prod=a=>a.reduce(mul,one), plus=a=>a.reduce(add,zero());
const gen=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function logatanh(x){let z=zero(),term=x;for(let k=0;k<90;k++){z=add(z,ldiv(term,2*k+1));term=mul(term,mul(x,x));}return add(sc(z,2),iv(0n,4n));}
const lambda=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),48);
if(lambda[1]>=87n*S)throw Error('unexpected lambda');
const n=320, expTerms=[one];
for(let k=1;k<=n+1;k++)expTerms.push(ldiv(mul(expTerms.at(-1),lambda),k));
const tail=2n*expTerms[n+1][1], expLambda=add(plus(expTerms.slice(0,n+1)),iv(0n,tail));
const exsh=div(one,expLambda);
const J=[one];for(let n=0;n<170;n++)J.push(ldiv(sc(J.at(-1),2*n+1),2*(n+2)));
const m=(p)=>mul(exsh,add(plus(expTerms.slice(0,n+1).flatMap((t,i)=>(i+p)%2?[]:[mul(t,J[(i+p)/2])])),iv(0n,tail)));
const mom=gen(5,j=>m(2*j+1)), z1=m(0), z2=mul(z1,z1);

const tm=gen(4,i=>sub(mom[i],mom[i+1]));
const de=sub(mul(tm[0],tm[2]),mul(tm[1],tm[1]));
const a=div(sub(mul(tm[1],tm[2]),mul(tm[0],tm[3])),de);
const b=div(sub(mul(tm[1],tm[3]),mul(tm[2],tm[2])),de);
const ds=sqrt(sub(mul(a,a),sc(b,4))),x=[ldiv(sub(neg(a),ds),2),ldiv(add(neg(a),ds),2)];
const gap=sub(x[1],x[0]),rw=[div(sub(mul(x[1],tm[0]),tm[1]),gap),div(sub(tm[1],mul(x[0],tm[0])),gap)];
if(x[0][0]<=0n||x[1][1]>=S||rw.some(w=>w[0]<=0n)) throw Error('Gaussian radial validation');
const overlap=(a,b)=>{if(a[0]>b[1]||b[0]>a[1])throw Error('moment mismatch')};
for(let j=0;j<=3;j++)overlap(tm[j],plus(rw.map((w,i)=>mul(w,pow(x[i],j)))));


const t=gen(6,j=>m(2*j)), H=gen(3,i=>gen(4,j=>j===3?neg(t[i+3]):t[i+j]));
for(let k=0;k<3;k++){
 const pk=H[k][k];if(pk[0]<=0n)throw Error('nonpositive spectator Hankel pivot');
 for(let j=k+1;j<=3;j++)H[k][j]=div(H[k][j],pk);
 H[k][k]=one;
 for(let i=k+1;i<3;i++){
  const z=H[i][k];for(let j=k+1;j<=3;j++)H[i][j]=sub(H[i][j],mul(z,H[k][j]));H[i][k]=zero();
 }
}
const co=gen(4,()=>one);
for(let k=2;k>=0;k--)co[k]=sub(H[k][3],plus(gen(2-k,j=>mul(H[k][j+k+1],co[j+k+1]))));
const at=x=>co.slice().reverse().reduce((p,a)=>add(mul(p,x),a),zero());
const sign=z=>z[0]>0n?1:z[1]<0n?-1:0;
const ranges=[];
let left=0n,sl=sign(at(iv(left)));
for(let i=1;i<=1000;i++){
 const right=BigInt(i)*S/1000n,sr=sign(at(iv(right)));
 if(!sr)continue;
 if(sr!==sl){ranges.push([left,right,sl]);}
 left=right;sl=sr;
}
if(ranges.length!==3)throw Error('spectator brackets');
const xx=ranges.map(([l,r,sl])=>{
 while(r-l>10n**20n){
  const m=(r+l)/2n,sm=sign(at(iv(m)));
  if(sm===0)break;
  if(sm===sl)l=m;else r=m;
 }
 if(l<=0n||r>=S||r-l>10n**49n)throw Error('wide spectator interval');
 return iv(l,r);
});
const ww=xx.map((v,i)=>{
 const [u,w]=xx.filter((_,j)=>j!==i);
 const n=add(sub(t[2],mul(add(u,w),t[1])),mul(mul(u,w),t[0])),d=mul(sub(v,u),sub(v,w));
 const weight=d[1]<0n?div(neg(n),neg(d)):div(n,d);
 if(weight[0]<=0n)throw Error('nonpositive spectator weight');
 return weight;
});
for(let i=0;i<t.length;i++)overlap(t[i],plus(ww.map((w,j)=>mul(w,pow(xx[j],i)))));
console.log(JSON.stringify({exactAngularChecks:checks,nonzeroVolume,scaledBy:String(S),activeScalars:x.map(sqrt),activeWeights:rw,spectatorScalars:xx.map(sqrt),spectatorWeights:ww},(_,v)=>typeof v==='bigint'?v.toString():v));
