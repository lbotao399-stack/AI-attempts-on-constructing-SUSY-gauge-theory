// Clear denominators in the exact joint Gaussian linear identities.
let checks=0n;
for(let d=2n;d<90n;d++)for(let v=0n;v<3n*d;v++){
 const c=3n*d, D=c-v; // c0=c/(2d), variance v/(2d)
 // Variables Z and R have variances 2d/D and v/(2d).
 // F = D/(2d) Z - R; L=v/(2d) Z + R.
 const covZF=D*2n*d;if(covZF!==2n*d*D)throw Error("Cov ZF");
 const varFNumer=D*D*2n*d+v*D*2n*d;
 if(varFNumer!==c*D*2n*d)throw Error("unchanged force variance");
 const cross=D*v*2n*d-v*D*2n*d;
 if(cross!==0n)throw Error("Cov LF");
 if(v!==0n && c===D)throw Error("sine deletion matters");
 checks+=4n;
}
console.log(checks.toString()+" exact covariance identities");