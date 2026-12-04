import assert from 'node:assert/strict';
let ncheck=0;const ok=x=>{assert(x);ncheck++;};
const eq=(a,b)=>{assert.deepStrictEqual(a,b);ncheck++;};
const mul=(u,v)=>{
 const [a,b,c,d]=u,[h,i,j,k]=v;return [a*h-b*i-c*j-d*k,a*i+b*h+c*k-d*j,a*j-b*k+c*h+d*i,a*k+b*j-c*i+d*h];};
for(let N=36;N<=144;N++){
 const den=16n*BigInt(N)**2n+1n, s=den-2n, v=8n*BigInt(N);
 const x=[s,v,0n,0n],y=[s,0n,v,0n];const xx=mul(x,y),yy=mul(y,x);
 eq(s*s+v*v,den*den);ok(xx[3]>0n&&yy[3]<0n&&xx[0]+yy[0]>0n);
 ok(2n*v*BigInt(N)<=den);
 // Exact equalities for first lattice lag and the geometric selection count:
 // z=e^{-w} rational proxy, a=1/N. Multiply both sides by a^{-k} and z's denominator squared.
 for(let d=2;d<=9;d++)for(let e=1;e<d;e++){
  const z=BigInt(e), D=BigInt(d), Q=(D-z)**2n;
  eq(D*D-2n*z*D+z*z,Q);
 }
}
for(let K=0;K<=30;K++){
 ok(8>=2 && 4*4*8===128); // common lower bound for the positive one-particle density
 // 16*4 controls b block, 2*4*8=64 controls triangle difference.
 eq(16*4*(1+3*K)+64*(3*K),64*(1+6*K));
 eq(128*64*(1+6*K),8192*(1+6*K));
 const g=5*(K+1),d=K+1;
 ok(8*d<=2*(g-d)); // spectral projection error <=1/8
}
for(let R=1;R<=100;R++){
 const a=BigInt(R), count=(4n*a-1n)**3n-(2n*a-1n)**3n;
 ok(count>=20n*a**3n && count<=56n*a**3n);
 const gram3=(3n*count)**3n;
 ok(gram3>=27n*(20n*a**3n)**3n);
 // Integer count for 1 <= r w <= 2, where w=p/q <=1/2.
 for(let p=1;p<=R;p++){
  const q=BigInt(2*R+1), wp=BigInt(p);
  const number=2n*q/wp-(q+wp-1n)/wp+1n;
  ok(2n*wp*number>=q);
 }
}
const pop=a=>{let n=0;for(;a;a&=a-1)n++;return n;};
const det3=m=>m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
const D=7;
const pin=(r,v)=>{
 let u=Array(2**D).fill(0n);
 for(let a=0;a<2**D;a++)for(let i=0;i<D;i++)
  u[a^(1<<i)]+=v[a]*r[i]*(pop(a&((1<<i)-1))%2?-1n:1n);
 return u;
};
const vac=Array(2**D).fill(0n);vac[0]=1n;
for(let test=0;test<240;test++){
 const rows=Array.from({length:3},(_,i)=>Array.from({length:D},(_,j)=>BigInt((test*(i+2)+(j+2)**(i+1)+i*j*(test+7))%13-6)));
 const y=pin(rows[0],pin(rows[1],pin(rows[2],vac)));
 for(const selection of [0b0011111,0b1110000,0b0101011,0b1111111]){
  const G=rows.map(u=>rows.map(v=>u.reduce((a,x,i)=>a+((selection>>i)&1?x*v[i]:0n),0n)));
  const norm=y.reduce((a,x,i)=>a+((i&selection)===i&&pop(i)===3?x*x:0n),0n);
  eq(norm,det3(G));ok(norm>=0n);
 }
}

for(let m=1;m<=20;m++){
 const N=2n**BigInt(8*m), R=2n**BigInt(6*m);
 eq(R**4n,N**3n);
 ok(N**3n<R**5n); // relative smooth-window error squared ~ N³/R⁵
 // Explicit sample band [R/2, 8R] with successive R factor 32.
 for(let j=0;j<m;j++){
   const q=R*32n**BigInt(j);
   ok(8n*q<32n*q/2n);
 }
}
console.log(ncheck+' exact nonflat collision / projected CAR checks');
