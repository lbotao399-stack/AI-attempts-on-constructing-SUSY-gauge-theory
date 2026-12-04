const P=(A,B)=>{let z=Array(A.length+B.length-1).fill(0n);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)z[i+j]+=A[i]*B[j];return z};
const df=k=>{let r=1n;for(let i=k;i>=1;i-=2)r*=BigInt(i);return r};
let seed=393221,n=0;const r=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>11)%8;
for(let k=0;k<2048;k++){
 const a=r(),b=r()%4,c=r()%4,d=r()%4,m=b+c+d;
 const Dn=df(2*b-1)*df(2*c-1)*df(2*d-1),Dd=df(2*m+1);
 let p=[1n];for(let j=0;j<a;j++)p=P(p,[1n,-1n]);for(let j=0;j<m;j++)p=P(p,[0n,2n,-1n]);
 const y=BigInt(r()),kden=7n,degree=BigInt(a+2*m);
 const v=p.reduce((z,w,i)=>z+w*y**BigInt(i)*kden**(degree-BigInt(i)),0n);
 if(v!==(kden-y)**BigInt(a)*(y*(2n*kden-y))**BigInt(m))throw Error('radial monomial');
 let lap= BigInt(m===0?-3*a:m===1?2:0);
 if(3n*(p[1]??0n)*Dn!==lap*Dd)throw Error('Laplacian first jet');
 n+=2;
 const j=r()+1;let gj=1n;for(let i=0;i<j;i++)gj*=BigInt(3+2*i);const gj1=gj*BigInt(3+2*j);
 if(gj1-3n*gj!==2n*BigInt(j)*gj)throw Error('gamma covariance');
 n++;
}
console.log(n+' exact radial polynomial, Laplacian and gamma covariance identities');
