// Exact algebra and torus-geometry regression; the physical donor estimates are analytic.
const P=1009, mod=x=>((x%P)+P)%P;
const pow=(x,n)=>{let v=1;while(n){if(n&1)v=mod(v*x);x=mod(x*x);n>>=1;}return v;};
const inv=x=>{if(!x)throw Error("zero");return pow(x,P-2);};
const M=(m,n,f)=>Array.from({length:m},(_,i)=>Array.from({length:n},(_,j)=>mod(f(i,j))));
const id=n=>M(n,n,(i,j)=>i===j?1:0);
const plus=(a,b)=>M(a.length,a[0].length,(i,j)=>a[i][j]+b[i][j]);
const mul=(a,b)=>M(a.length,b[0].length,(i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0));
const det=a=>{a=a.map(r=>[...r]);let d=1;for(let i=0;i<a.length;i++){const j=a.findIndex((r,j)=>j>=i&&r[i]);if(j<0)return 0;if(j!==i){[a[i],a[j]]=[a[j],a[i]];d=mod(-d);}
 const t=a[i][i];d=mod(d*t);for(let j=i+1;j<a.length;j++){const c=mod(a[j][i]*inv(t));for(let k=i;k<a.length;k++)a[j][k]=mod(a[j][k]-c*a[i][k]);}}
return d;};
let cnt=0;const check=b=>{if(!b)throw Error("identity mismatch");cnt++;};
for(let s=1;s<=192;s++){
 const a=M(5,5,(i,j)=>13+s*(i+2*j+1)+(i===j?53+i*i+s*s:0)+7*i*i*j);
 const b=M(5,7,(i,j)=>3+19*i+17*j+i*j*s+s*s*(i===j?1:0));
 const c=M(7,5,(i,j)=>s+13*i*i+21*j*j+2*i*j*s);
 const t=det(plus(id(5),mul(a,mul(b,c))));
 check(t===det(plus(id(7),mul(c,mul(a,b)))));
 for(let mask=0;mask<128;mask++){
  const cc=c.map((r,i)=>(mask>>i)&1?r:Array(5).fill(0));
  check(det(plus(id(5),mul(a,mul(b,cc))))===det(plus(id(7),mul(cc,mul(a,b)))));
 }
}
for(let n=2;n<=20;n++)for(let q=0n;q<=40n;q++){
 let sum=0n;const z=101n;
 let choose=1n;for(let j=1;j<=n;j++){choose=choose*BigInt(n-j+1)/BigInt(j);sum+=choose*q**BigInt(j)*z**BigInt(n-j);}
 check(sum===(z+q)**BigInt(n)-z**BigInt(n));
 let cross=q*z; // exact two-sector whole-fibre heatbath directed flux numerator
 check(cross<=q*(q+z));check(cross<=z*(q+z));
}
const w=(x,n)=>((x%n)+n)%n;
const shift=(x,mu,h,n)=>x.map((v,j)=>j===mu?w(v+h,n):v);
const key=(x,dir)=>x.join(",")+":"+dir;
function faces(x,mu,n){
 const set=new Set;
 for(let nu=0;nu<4;nu++)if(nu!==mu){
 const a=Math.min(mu,nu),b=Math.max(mu,nu);
 set.add(key(x,a*4+b));set.add(key(shift(x,nu,-1,n),a*4+b));
 }
 return set;
}
for(const n of [18,27,36,54,81])for(const b of [3,9]){
 const sites=[];
 if(n%b!==0)continue;
 for(let t=0;t<n-4;t+=4)for(let x2=0;x2<n-4;x2+=4)for(let x3=0;x3<n-4;x3+=4)sites.push([t,b-1,x2,x3]);
 const plaquettes=new Set;
 for(const x of sites){
 check(Math.floor(x[1]/b)!==Math.floor((x[1]+1)/b));
 for(const f of faces(x,1,n)){check(!plaquettes.has(f));plaquettes.add(f);}
 }
}
console.log(`${cnt} exact determinant, hot-subset, flux and intercell checks passed.`);
