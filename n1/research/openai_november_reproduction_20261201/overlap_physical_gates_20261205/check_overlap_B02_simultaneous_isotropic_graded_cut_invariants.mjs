// Two copies of adjoint 3: exact color invariants of all exterior degrees.
const bit=[1,2,4,8,16,32], eps=(a,b,c)=>a===b||a===c||b===c?0n:((a-b)*(b-c)*(a-c)<0?1n:-1n);
function wedge(p,q){const z=new Map();for(const [a,x] of p)for(const [b,y] of q)if(!(a&b)){
 let s=0;for(let i=0;i<6;i++)if(b&bit[i])for(let j=i+1;j<6;j++)if(a&bit[j])s++;
 const k=a|b;z.set(k,(z.get(k)||0n)+(s%2?-x*y:x*y));}return z;}
const mono=(i,x=1n)=>new Map([[i,x]]);
const add=(p,q)=>{for(const [i,x]of q)p.set(i,(p.get(i)||0n)+x);return p;};
const e=(copy,a)=>mono(bit[3*copy+a]);
function dual(copy,a){return wedge(e(copy,(a+1)%3),e(copy,(a+2)%3));}
const dot=(p,q)=>p.reduce((v,x,i)=>add(v,wedge(x,q[i])),new Map());
const rows=i=>[0,1,2].map(j=>e(i,j)), duals=i=>[0,1,2].map(j=>dual(i,j));
const f=[[0,mono(0)],[2,dot(rows(0),rows(1))],[3,mono(7)],[3,mono(56)],[3,dot(rows(0),duals(1))],[3,dot(duals(0),rows(1))],[4,dot(duals(0),duals(1))],[6,mono(63)]];
function rotate(p,R){let out=new Map();for(const [k,h] of p){let x=mono(0,h);for(let i=0;i<6;i++)if(k&bit[i]){const old=i%3,block=i-old;
 x=wedge(x,new Map([0,1,2].map(j=>[bit[block+j],R[j][old]])));}add(out,x);}return out;}
let count=0;for(let i=-2n;i<=2n;i++)for(let j=-2n;j<=2n;j++)for(let k=-2n;k<=2n;k++){
const s=i*i+j*j+k*k,w=1n-s,x=2n*i,y=2n*j,z=2n*k,d=(1n+s)**2n;
const R=[[d-2n*(y*y+z*z),2n*(x*y-z*w),2n*(x*z+y*w)],[2n*(x*y+z*w),d-2n*(x*x+z*z),2n*(y*z-x*w)],[2n*(x*z-y*w),2n*(y*z+x*w),d-2n*(x*x+y*y)]];
for(const [degree,p] of f){const a=rotate(p,R);for(let mask=0;mask<64;mask++){if((a.get(mask)||0n)!==(p.get(mask)||0n)*d**BigInt(degree))throw Error('invariant');}count++;}
}
const dotScalar=(p,q)=>[...p].reduce((v,[k,x])=>v+x*(q.get(k)||0n),0n);
for(let i=0;i<8;i++)for(let j=0;j<8;j++){const x=dotScalar(f[i][1],f[j][1]);if(i===j?x<=0n:x!==0n)throw Error('independent');count++;}
console.log(count);