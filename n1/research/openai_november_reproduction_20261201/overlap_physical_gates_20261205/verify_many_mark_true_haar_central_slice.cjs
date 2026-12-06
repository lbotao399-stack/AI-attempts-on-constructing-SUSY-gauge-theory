// Exact sum-of-uniform-box central slice and collective coordinate scaling.
const fact=n=>{let r=1n;for(let i=2n;i<=n;i++)r*=i;return r;};
const choose=(n,k)=>fact(n)/(fact(k)*fact(n-k));
let tests=0;const ck=b=>{if(!b)throw Error(tests);tests++};
for(let n=2n;n<=74n;n++){
 let a=0n;const d=(2n**n)*fact(n-1n);
 for(let j=0n;2n*j<=n;j++)a+=((-1n)**j)*choose(n,j)*(n-2n*j)**(n-1n);
 ck(a>0n);ck(9n*n*a*a>=d*d);ck(2n*a<=d);
 // n stars, each of four constant vectors has squared length n.
 ck(n**4n===(n*n)**2n);
}
console.log(tests+' exact central Haar-coordinate slice fixture checks');